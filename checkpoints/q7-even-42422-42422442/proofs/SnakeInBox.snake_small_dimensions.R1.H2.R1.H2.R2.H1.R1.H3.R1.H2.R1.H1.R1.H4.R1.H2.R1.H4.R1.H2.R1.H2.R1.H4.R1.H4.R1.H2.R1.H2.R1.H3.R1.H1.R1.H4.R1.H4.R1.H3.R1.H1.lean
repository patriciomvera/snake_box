import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37699 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 140750776918086) (lf 286725)) (node (lf 1581231) (lf 1116988376039227438) (lf 140753058463758) (lf 1581231)) (node (lf 120960038027460) (lf 9150449844055423057960) (lf 1153052360986968152) (lf 120960038027460)) (node (lf 68727060930637) (lf 9150666030031676768320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239499) (lf 3522875) (lf 129749619949576) (lf 3154239499)) (node (lf 101717107859607) (lf 1080973874818842696) (lf 101165136740374) (lf 101717107859607)) (node (lf 6510288983) (lf 8265006130714777223212) (lf 6510288983) (lf 6510288983)) (node (lf 141303419363561) (lf 9298167937122211463254) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 156136825651212) (lf 3244397) (lf 140750776483848) (lf 156136825651212)) (node (lf 16980123837) (lf 6641584558137745408030) (lf 1153049058962374692) (lf 16980123837)) (node (lf 14967038111) (lf 112161863598126) (lf 14967038111) (lf 14967038111)) (node (lf 136905775538391) (lf 108862053597198) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 22542605918217) (lf 1080953531370700830) (lf 1044953867785797644) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 9298059819944828796958) (lf 140753059119208) (lf 1026932878448541828)) (node (lf 7986864231) (lf 9298239976024551850036) (lf 7986864231) (lf 7986864231)) (node (lf 14020088513050675216444) (lf 1130512369261789222) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1062968269717995608) (lf 1335443)) (node (lf 12282405043) (lf 12215148598) (lf 7231862348601457147924) (lf 12282405043)) (node (lf 12322920488879407054918) (lf 9371864816135868874792) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091565) (lf 8265105225299742343240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 172051) (lf 3211591) (lf 891795194289242120) (lf 172051)) (node (lf 136902151184567) (lf 1144026466477916236) (lf 1098960780235767830) (lf 136902151184567)) (node (lf 778333) (lf 9371864818334892130348) (lf 778333) (lf 778333)) (node (lf 16443662515) (lf 10401988616) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 3342711) (lf 140753058463752) (lf 319523)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 891803991053746214) (lf 12953575607)) (node (lf 843877) (lf 9298122879135705120814) (lf 843877) (lf 843877)) (node (lf 9372063017957968363702) (lf 101165472841748) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1044936279962468516) (lf 900827139132686376) (lf 891795194289242126) (lf 1044936279962468516)) (node (lf 44535120453701) (lf 8855401012569777553438) (lf 140750642348100) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 112162400469046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544902529086) (lf 138001864130628) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 1130538762238869612) (lf 13221798021)) (node (lf 99517816152213) (lf 918841539252813888) (lf 1044936278552674324) (lf 99517816152213)) (node (lf 14430134419) (lf 9372026945722454507560) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 139651667968076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838921751) (lf 3162451) (lf 140748494503944) (lf 5838921751)) (node (lf 516139) (lf 16912769148) (lf 7969741127546529169444) (lf 516139)) (node (lf 1728715) (lf 9298239971626505338924) (lf 1728715) (lf 1728715)) (node (lf 13724936101522781798452) (lf 118757658394632) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88255274414894044026257412) (lf 3441023) (lf 972858889278226444) (lf 88255274414894044026257412)) (node (lf 21475369020) (lf 9150368773764572102686) (lf 8781713119864653971494) (lf 21475369020)) (node (lf 1990891) (lf 105565196386356) (lf 1990891) (lf 1990891)) (node (lf 136905775554745) (lf 1062934734277804054) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 59926403915789) (lf 878301994438541356) (lf 101166210138126) (lf 59926403915789)) (node (lf 57730333810761) (lf 7527046293573482151976) (lf 8781623065464292442182) (lf 57730333810761)) (node (lf 132506789404873) (lf 9298167919530025418806) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358969585) (lf 138005219573878) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 108862792450183) (lf 3408175) (lf 91262015340552) (lf 108862792450183)) (node (lf 9002857884217955877012) (lf 1135014321366990912) (lf 8707908119275567382548) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 98967589650476) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762366017710) (lf 131955757547606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 3440993) (lf 130854232637448) (lf 1543675913)) (node (lf 1400987) (lf 1080987068958376032) (lf 8560181053094384680996) (lf 1400987)) (node (lf 138553499295948) (lf 9297978763947629002798) (lf 138553499295948) (lf 138553499295948)) (node (lf 66528440377431) (lf 137999849668620) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 56628540203047) (lf 819744752982736926) (lf 140748628738060) (lf 56628540203047)) (node (lf 1614019) (lf 8855256897381701435422) (lf 1098987173078532166) (lf 1614019)) (node (lf 6778560549) (lf 9298077846437966217268) (lf 6778560549) (lf 6778560549)) (node (lf 136904835801273) (lf 1044925283906158628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 61026049777679) (lf 1135001675037114412) (lf 972886377069330446) (lf 61026049777679)) (node (lf 15772262603) (lf 7527082322370501181480) (lf 1071986461069115472) (lf 15772262603)) (node (lf 1925227) (lf 9371864829330008408128) (lf 1925227) (lf 1925227)) (node (lf 9482770506747171569856) (lf 140750642962500) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 138004279394384) (lf 77978150488493595035746308)) (node (lf 16174653609) (lf 864790095440904244) (lf 140753461166094) (lf 16174653609)) (node (lf 129757137707204) (lf 109962437656616) (lf 9003074085033454960744) (lf 129757137707204)) (node (lf 68726792429613) (lf 9372062987713613070400) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448981879698046982) (lf 3440961) (lf 738671705165299720) (lf 9961448981879698046982)) (node (lf 135801968418967) (lf 1144024264971190339) (lf 1071957876451164182) (lf 135801968418967)) (node (lf 6510288969) (lf 9371810775139363586092) (lf 6510288969) (lf 6510288969)) (node (lf 16175177961) (lf 9372062999808240975958) (lf 16175177961) (lf 16175177961))) (node (node (lf 1288081174635470870) (lf 3408241) (lf 130849266335752) (lf 1288081174635470870)) (node (lf 1135012671898681516) (lf 7527028273677414498334) (lf 1153052357497307172) (lf 1135012671898681516)) (node (lf 12986944728738600517712) (lf 9150503890549486485550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672183) (lf 127553751547918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1333122667058085924) (lf 1116979577060089886) (lf 1071984262045827084) (lf 1333122667058085924)) (node (lf 5839052807) (lf 8265060166213724373022) (lf 140753461772398) (lf 5839052807)) (node (lf 7986798631) (lf 105565330604086) (lf 7986798631) (lf 7986798631)) (node (lf 141304224719069) (lf 1130522264866586662) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3473689) (lf 140754334449752) (lf 872488965)) (node (lf 16308920467) (lf 1008906383028650038) (lf 8781388850795878055956) (lf 16308920467)) (node (lf 6510223437) (lf 136350717116456) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 9298167929425630068808) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10000416900) (lf 3457353) (lf 1062931982679457800) (lf 10000416900)) (node (lf 136902151184553) (lf 14362894422) (lf 8707836062781040951318) (lf 136902151184553)) (node (lf 778315) (lf 136350985551916) (lf 778315) (lf 778315)) (node (lf 9224480056519836713138) (lf 90170355646472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 3187075) (lf 140753461166088) (lf 1368227)) (node (lf 12819292319) (lf 8855211861385427648542) (lf 972868784883367974) (lf 12819292319)) (node (lf 843843) (lf 9298167915131978907694) (lf 843843) (lf 843843)) (node (lf 9372058511608756486326) (lf 137998642053140) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154468875) (lf 11274838056) (lf 140747554865166) (lf 3154468875)) (node (lf 48933703852103) (lf 8855446048566051340318) (lf 1153040265016705092) (lf 48933703852103)) (node (lf 62129454227529) (lf 9150503894947532996662) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304358953199) (lf 16845832272) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 1130537662861443182) (lf 1543577607)) (node (lf 103916265447573) (lf 13087801408) (lf 882786896194338836) (lf 103916265447573)) (node (lf 48934106587207) (lf 6715398563727063498796) (lf 48934106587207) (lf 48934106587207)) (node (lf 7449960495) (lf 9298122895628379537484) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532435) (lf 3359063) (lf 91264834125832) (lf 118208171532435)) (node (lf 1564861) (lf 17046683715) (lf 891813892295540772) (lf 1564861)) (node (lf 1663131) (lf 9372080991117006307372) (lf 1663131) (lf 1663131)) (node (lf 139104664576181) (lf 129752774836232) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 89620801413150) (lf 1044917583901540364) (lf 125906229502117)) (node (lf 12953559225) (lf 7379508364282998194206) (lf 1153055656166457382) (lf 12953559225)) (node (lf 1990819) (lf 9298023803242437673012) (lf 1990819) (lf 1990819)) (node (lf 136905775456473) (lf 1107970730551590934) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11611234469) (lf 900814488306286627) (lf 1044926379994693646) (lf 11611234469)) (node (lf 99135754527527676485877828) (lf 9297933724652820332584) (lf 9076861042636729712710) (lf 99135754527527676485877828)) (node (lf 136904835899593) (lf 109964048269376) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304358904001) (lf 1130512371275055172) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9740205152082650513412) (lf 3277107) (lf 118753161478152) (lf 9740205152082650513412)) (node (lf 65425170161703) (lf 918844280247222339) (lf 9076861015148939018260) (lf 65425170161703)) (node (lf 135804250415255) (lf 9297969755648862617644) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144045712696983726) (lf 131956428636256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 153933104447496) (lf 3539297) (lf 972885277557686280) (lf 153933104447496)) (node (lf 1548349) (lf 1117024662070427760) (lf 972867685371740196) (lf 1548349)) (node (lf 8523620447) (lf 105564793733166) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511223) (lf 10402529292) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88859811120685952352403462) (lf 900827138461597726) (lf 129754720993292) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 105563719991326) (lf 129754720993360) (lf 1613893)) (node (lf 15638241445) (lf 131953475846196) (lf 15638241445) (lf 15638241445)) (node (lf 9187586568371679461560) (lf 1071946881670430756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11142328850567594852366) (lf 864786790262095907) (lf 140750776483854) (lf 11142328850567594852366)) (node (lf 1679437) (lf 7084369471799921393704) (lf 140753461166160) (lf 1679437)) (node (lf 15906726091) (lf 136352327729216) (lf 15906726091) (lf 15906726091)) (node (lf 3162371) (lf 138001997496390) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 138004682096720) (lf 1335429)) (node (lf 1974441) (lf 963869287243235380) (lf 7231799298206673846292) (lf 1974441)) (node (lf 7449862225) (lf 9150485872852442087464) (lf 1153052362060709992) (lf 7449862225)) (node (lf 139104396091627) (lf 8855355999663247949896) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3547567) (lf 81369229328392) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 13690830915) (lf 8707745990788493377558) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 8265042159511796252716) (lf 136904298930391) (lf 136904298930391)) (node (lf 1990771) (lf 9298276029010826690656) (lf 1990771) (lf 1990771))) (node (node (lf 14966579351) (lf 3195253) (lf 1044953867785797640) (lf 14966579351)) (node (lf 4362592287) (lf 8855193846986918133790) (lf 972878685722574886) (lf 4362592287)) (node (lf 1585320401323098192) (lf 123156980039726) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310421719) (lf 138004682096654) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128104447402149) (lf 1144003926154002462) (lf 140753461166092) (lf 128104447402149)) (node (lf 118210990497927) (lf 9371864810638310735902) (lf 7969885260326791331908) (lf 118210990497927)) (node (lf 15638257863) (lf 9298023804341949300790) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513900345131228) (lf 1130533259983028262) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1130534363923857512) (lf 1409392645)) (node (lf 64324987297813) (lf 1135007169977540662) (lf 7969741118750436147220) (lf 64324987297813)) (node (lf 7584096337) (lf 9150548923247225389096) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368015970476) (lf 9298276015816687157320) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12080816260) (lf 3539277) (lf 101166075904008) (lf 12080816260)) (node (lf 1116994424628740264) (lf 15033983072) (lf 1153049058022850582) (lf 1116994424628740264)) (node (lf 1810643) (lf 9150548925446248644652) (lf 1810643) (lf 1810643)) (node (lf 68727329415221) (lf 12349300744) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29140078370853) (lf 3416479) (lf 5368823820) (lf 29140078370853)) (node (lf 17114325151) (lf 6715398556030482104350) (lf 1098969576328790054) (lf 17114325151)) (node (lf 1925349) (lf 9372026949020989390894) (lf 1925349) (lf 1925349)) (node (lf 66528440295513) (lf 140754333892628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15772000427) (lf 1080956280485314600) (lf 891802890870751246) (lf 15772000427)) (node (lf 48933166964745) (lf 9298239963929923944478) (lf 1153051260133146692) (lf 48933166964745)) (node (lf 66527500509225) (lf 131953610063926) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099734106302) (lf 138004280049768) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 140753461272686) (lf 2617368583)) (node (lf 134702591025301) (lf 1008911876090232867) (lf 972858889278717972) (lf 134702591025301)) (node (lf 65426781003847) (lf 7895990184446622285868) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735787) (lf 9371954907919625748556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782210711) (lf 3539287) (lf 1071947978161569800) (lf 118209782210711)) (node (lf 2056381) (lf 1080981569252753494) (lf 1062950678135930916) (lf 2056381)) (node (lf 8389402717) (lf 8264952088618760306734) (lf 8389402717) (lf 8389402717)) (node (lf 139104664461493) (lf 134150821412872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412490009117514285188) (lf 756694358199435294) (lf 90165322481676) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 8264952079822667284510) (lf 1044942878038360132) (lf 17248559289)) (node (lf 7852597349) (lf 8265042163909842763828) (lf 7852597349) (lf 7852597349)) (node (lf 141303956283609) (lf 101166076878884) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15906218149) (lf 11543273516) (lf 118759604551694) (lf 15906218149)) (node (lf 128107668906181) (lf 7527055300772736909352) (lf 1071975465952673872) (lf 128107668906181)) (node (lf 132506789159081) (lf 9150485886046581620800) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304224751809) (lf 1130522266879852612) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 3020005387) (lf 3359031) (lf 90162369511432) (lf 3020005387)) (node (lf 11437512784544503578646) (lf 13422362691) (lf 7305649325995941199894) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 8264961094718503436332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 136355548954736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 153937533632520) (lf 3309923) (lf 1098986069003108360) (lf 153937533632520)) (node (lf 8389140541) (lf 1144046257687216240) (lf 1098968476817162276) (lf 8389140541)) (node (lf 6376054815) (lf 9150449847353957941294) (lf 6376054815) (lf 6376054815)) (node (lf 65428660084791) (lf 138004547862540) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 127005875364007) (lf 10603487262) (lf 140750642249740) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 9298023791147809767454) (lf 17181376592) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 8855401024664405458996) (lf 16443547845) (lf 16443547845)) (node (lf 1024123) (lf 1107975678689460260) (lf 1024123) (lf 1024123))) (node (node (lf 12819226791) (lf 918829992434565166) (lf 130849266335758) (lf 12819226791)) (node (lf 59928820162573) (lf 8264961092519480180776) (lf 9003056061838852423768) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 8855401031261475225664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227907) (lf 1130531063107223622) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 17180876880) (lf 1335431)) (node (lf 3691421747) (lf 1144013269854871604) (lf 8707538824106122330132) (lf 3691421747)) (node (lf 7449698319) (lf 7896125290236420390952) (lf 1153052362329145452) (lf 7449698319)) (node (lf 130307900154029) (lf 131954818023496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 3260741) (lf 140747420631048) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1080976073842098252) (lf 1153030366324899862) (lf 9076653868811560468630)) (node (lf 136354476007638) (lf 112161729380396) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986896979) (lf 9372081028500401651824) (lf 7986896979) (lf 7986896979))) (node (node (lf 1843393) (lf 3162487) (lf 140751984590856) (lf 1843393)) (node (lf 8523341879) (lf 6420241643651337650206) (lf 140749837746214) (lf 8523341879)) (node (lf 15101305049) (lf 139649654702126) (lf 15101305049) (lf 15101305049)) (node (lf 140204310323383) (lf 17181925390) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416524453) (lf 783718697226534947) (lf 101165002031118) (lf 12416524453)) (node (lf 1035937878814244998) (lf 136350046027806) (lf 1044942872669454404) (lf 1035937878814244998)) (node (lf 16040911015) (lf 8265042165009354391606) (lf 16040911015) (lf 16040911015)) (node (lf 9335178535360133824700) (lf 1130538757541249062) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1071986464089030764) (lf 4630683653)) (node (lf 11363716799950764670996) (lf 900825483422752832) (lf 882806691967041556) (lf 11363716799950764670996)) (node (lf 12396716473473078755400) (lf 9298167911833444024360) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211051) (lf 123158993305676) (lf 7584211051) (lf 7584211051))) (node (node (lf 2080563207) (lf 3539279) (lf 972867685371379720) (lf 2080563207)) (node (lf 499763) (lf 16107724912) (lf 828753601907441700) (lf 499763)) (node (lf 1827027) (lf 9150593961442522431532) (lf 1827027) (lf 1827027)) (node (lf 13724936103172250681444) (lf 108862053597192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 675621309442588684) (lf 88253503491431971867082756)) (node (lf 175926223028284) (lf 95668115193886) (lf 1153040263003439142) (lf 175926223028284)) (node (lf 1925351) (lf 7084369478396991160372) (lf 1925351) (lf 1925351)) (node (lf 1693419988264484952) (lf 882790749182656534) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8633859947400709554314) (lf 1144006675268616232) (lf 1062939679260966926) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 9372080983420424912926) (lf 1107994367903793222) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 8265105215404137693238) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002361) (lf 138004682702958) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4765048839) (lf 3457321) (lf 140754334695542) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 1080971125838446656) (lf 140747421122580) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 9297942734051098345516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735727) (lf 9298276018015710412876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419851410) (lf 3539291) (lf 12348686344) (lf 963870386419851410)) (node (lf 2056383) (lf 1135024762163740739) (lf 8560172045895129923620) (lf 2056383)) (node (lf 1024093) (lf 7896026214343152943150) (lf 1024093) (lf 1024093)) (node (lf 1117027414004498612) (lf 17181138952) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 30239724216359) (lf 783715955963707422) (lf 101166210138124) (lf 30239724216359)) (node (lf 565315) (lf 7379517371482252951582) (lf 972886383511928902) (lf 565315)) (node (lf 7315693637) (lf 7896125296833490157620) (lf 7315693637) (lf 7315693637)) (node (lf 136905641107641) (lf 1130512369127571492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1433647) (lf 1008900885470511148) (lf 891820483057057806) (lf 1433647)) (node (lf 1044953874296258756) (lf 8855220874082240544808) (lf 1062977062656868432) (lf 1044953874296258756)) (node (lf 8855486620552901755048) (lf 8265060184905422045248) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141303956250849) (lf 1071964473856475204) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 5167751181) (lf 3359035) (lf 108856348885000) (lf 5167751181)) (node (lf 101717107957927) (lf 963880284506996808) (lf 7969741119849947774998) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 7379562415175108132908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662138960) (lf 139654620758136) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6241296397) (lf 3260777) (lf 1044943972181000200) (lf 6241296397)) (node (lf 499757) (lf 1144052854756982908) (lf 8781623046772594769956) (lf 499757)) (node (lf 15101321431) (lf 8265042160611307880494) (lf 15101321431) (lf 15101321431)) (node (lf 65427854778423) (lf 137999849668622) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 8486285992611741450374) (lf 963859941058854942) (lf 118753162035212) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 7896107270340352737310) (lf 1108004267937939544) (lf 1026932878649893058)) (node (lf 7449944167) (lf 9150593965840568942644) (lf 7449944167) (lf 7449944167)) (node (lf 2056435) (lf 101166211096614) (lf 2056435) (lf 2056435))) (node (node (lf 11745468585) (lf 963865988708352046) (lf 1071975465952673806) (lf 11745468585)) (node (lf 100344827939109294114947084) (lf 105564391079976) (lf 9076861052532334362712) (lf 100344827939109294114947084)) (node (lf 62129722712109) (lf 8855446067257749012544) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326211) (lf 1130534361642156102) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 140754334302278) (lf 90119)) (node (lf 16174817455) (lf 1135002774548742190) (lf 1108015258624950286) (lf 16174817455)) (node (lf 129756131049668) (lf 9298023796645367906344) (lf 1153055659521900632) (lf 129756131049668)) (node (lf 68727060930605) (lf 9298239982621621616704) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080497671) (lf 3350935) (lf 130849265795080) (lf 2080497671)) (node (lf 135802102669479) (lf 1135017068199903304) (lf 972878684648833046) (lf 135802102669479)) (node (lf 66526426882121) (lf 8855301941074556616748) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175194345) (lf 9371954913417183887446) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302559) (lf 3309933) (lf 118753162035208) (lf 1302559)) (node (lf 12685058221) (lf 6715371534432717832222) (lf 8781713118765142343716) (lf 12685058221)) (node (lf 17114587295) (lf 7896125293534955274286) (lf 17114587295) (lf 17114587295)) (node (lf 136905775538359) (lf 138001997414414) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241189) (lf 1080950779504255006) (lf 1062968266563715084) (lf 57727112241189)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1071986466035187820) (lf 1630279)) (node (lf 7449927751) (lf 9372026952319524274228) (lf 7449927751) (lf 7449927751)) (node (lf 14020088513050138345532) (lf 91269867634726) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3375385) (lf 1071975468972752984) (lf 1597587)) (node (lf 12148170899) (lf 12214362166) (lf 738671708118220820) (lf 12148170899)) (node (lf 12322848423588385046542) (lf 117659019165736) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127590605) (lf 9150548940839411433544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 172037) (lf 3260743) (lf 82468740972552) (lf 172037)) (node (lf 136901614297257) (lf 1144026468625399884) (lf 1107967979624726550) (lf 136901614297257)) (node (lf 761939) (lf 117659287601196) (lf 761939) (lf 761939)) (node (lf 16577880275) (lf 16844439560) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 3424633) (lf 1071986461069115400) (lf 352291)) (node (lf 12953575583) (lf 94568603549726) (lf 8560181054193896308774) (lf 12953575583)) (node (lf 942181) (lf 9371909855430677545006) (lf 942181) (lf 942181)) (node (lf 9372063017957968232630) (lf 101165002874900) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1400875) (lf 918826693899681832) (lf 82468740972558) (lf 1400875)) (node (lf 48933166964805) (lf 9150548917749667250206) (lf 8560262135479863541828) (lf 48933166964805)) (node (lf 1908841) (lf 7896125297933001785398) (lf 1908841) (lf 1908841)) (node (lf 14093884496544902398014) (lf 108864000450630) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 107763146588293) (lf 3178789) (lf 140753327317100) (lf 107763146588293)) (node (lf 134702322573477) (lf 12885426211) (lf 1062950677062189076) (lf 134702322573477)) (node (lf 16309182611) (lf 9298275998224501112872) (lf 16309182611) (lf 16309182611)) (node (lf 7584210991) (lf 8265105227498765598796) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650327059) (lf 3277139) (lf 101166210138120) (lf 30238650327059)) (node (lf 1007679) (lf 16912449603) (lf 8707610890496253411364) (lf 1007679)) (node (lf 2056403) (lf 9372026947921477763116) (lf 2056403) (lf 2056403)) (node (lf 13724936103172250566708) (lf 138003205521416) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 99517413531813) (lf 3473791) (lf 1044916484389896204) (lf 99517413531813)) (node (lf 12953575609) (lf 9297942726354516951070) (lf 9076861025044543668262) (lf 12953575609)) (node (lf 1925315) (lf 7896071253637961613364) (lf 1925315) (lf 1925315)) (node (lf 141303956300009) (lf 1130533258909286422) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11068316684945203691532) (lf 864785690750451747) (lf 882796790993436686) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 94569274638376) (lf 1153040265150922822) (lf 48933703852041)) (node (lf 136904835915977) (lf 9371954895824997842998) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304358969569) (lf 17181376667) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4899020807) (lf 3457327) (lf 12348129288) (lf 4899020807)) (node (lf 9002857885867424645268) (lf 1144019869408149568) (lf 8781695095570539806740) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 7896017206044386557996) (lf 122610110881991) (lf 122610110881991)) (node (lf 1080995317913796782) (lf 136353804124246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5972877333) (lf 3473761) (lf 17181376520) (lf 5972877333)) (node (lf 2056363) (lf 1135030262339436640) (lf 8781541981979301953572) (lf 2056363)) (node (lf 1826911) (lf 9371765740242601426990) (lf 1826911) (lf 1826911)) (node (lf 66528440377399) (lf 16845832204) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88858040197222780681601030) (lf 864780749256523806) (lf 107764488110092) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 9371765731446508404766) (lf 140750777417798) (lf 1630403)) (node (lf 15906709733) (lf 9371864822732938641460) (lf 15906709733) (lf 15906709733)) (node (lf 9445854497302812360920) (lf 1130531060825522212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11142112669538808283150) (lf 1135014320024813612) (lf 1044943972181000206) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 98967321215016) (lf 1099008059235991632) (lf 13758980235)) (node (lf 7449976939) (lf 117660629778496) (lf 7449976939) (lf 7449976939)) (node (lf 9482770506746634698944) (lf 140750642700356) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 129752774836304) (lf 1106053)) (node (lf 1581229) (lf 918841538447507508) (lf 6051207677487115059220) (lf 1581229)) (node (lf 7449747531) (lf 7896107275837910876200) (lf 9076861061328427384936) (lf 7449747531)) (node (lf 68726792233005) (lf 9372081002112122585152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3473729) (lf 747678904554258440) (lf 1204243)) (node (lf 105015642742935) (lf 1144024269602144328) (lf 140749837615126) (lf 105015642742935)) (node (lf 8120967257) (lf 7527172396562072010796) (lf 8120967257) (lf 8120967257)) (node (lf 17248952557) (lf 9150666047623862812768) (lf 17248952557) (lf 17248952557))) (node (node (lf 1288081174635470862) (lf 3457393) (lf 134148203872264) (lf 1288081174635470862)) (node (lf 1564735) (lf 92369580261406) (lf 882806693175001126) (lf 1564735)) (node (lf 1585320401457348696) (lf 9298077843139431333934) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775440087) (lf 138004279394318) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1333122667058085896) (lf 1134996726899245086) (lf 1071986461069115404) (lf 1333122667058085896)) (node (lf 6912794631) (lf 8855355976573503766558) (lf 140753864425588) (lf 6912794631)) (node (lf 6912794663) (lf 8265006136212335362102) (lf 6912794663) (lf 6912794663)) (node (lf 141304224653533) (lf 1044926383417786406) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1062977065811017832) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 1080963977066709046) (lf 1153011674492731412) (lf 8929043885775664726162)) (node (lf 7583965261) (lf 138549740404776) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 9371954905720602493000) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12080816274) (lf 3391821) (lf 1071939182068416520) (lf 12080816274)) (node (lf 864792845495992488) (lf 15033172003) (lf 8781623039076013375510) (lf 864792845495992488)) (node (lf 1007699) (lf 138550008840236) (lf 1007699) (lf 1007699)) (node (lf 2007157) (lf 137999715434504) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 3219847) (lf 90162369511436) (lf 1400995)) (node (lf 17114325175) (lf 9150359766565317345310) (lf 1044926379995037734) (lf 17114325175)) (node (lf 942187) (lf 9371954891426951331886) (lf 942187) (lf 942187)) (node (lf 2039929) (lf 972862741596012564) (lf 2039929) (lf 2039929))) (node (node (lf 7181033515) (lf 13087604776) (lf 747687700647411726) (lf 7181033515)) (node (lf 57729796874311) (lf 9298167906335885885470) (lf 1153049061109858372) (lf 57729796874311)) (node (lf 66528037642313) (lf 9298077847537477845046) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358887647) (lf 118759605100632) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1108016360619688046) (lf 2617319431)) (node (lf 134702859493557) (lf 963875884313002048) (lf 8560172037099036901396) (lf 134702859493557)) (node (lf 65426915254343) (lf 7084333445201925619756) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523735143) (lf 8855446073854818779212) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 3408215) (lf 972868784883023880) (lf 118209782145171)) (node (lf 1548467) (lf 17047249022) (lf 101166076264484) (lf 1548467)) (node (lf 9224371956932425629850) (lf 7084360467899201519662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028069) (lf 138004547862536) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229436549) (lf 95668450910254) (lf 747687700647411724) (lf 125906229436549)) (node (lf 1581245) (lf 7527082316872943042590) (lf 1153056755678101542) (lf 1581245)) (node (lf 8929278100447367282850) (lf 9371810779537410097204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905775456441) (lf 140754333909014) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15906218155) (lf 900827139401121836) (lf 1071947978161569806) (lf 15906218155)) (node (lf 119310502125765) (lf 6641611585233067819048) (lf 1153052359779008582) (lf 119310502125765)) (node (lf 136904835899561) (lf 7896107289032050409536) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304358772929) (lf 107762542051396) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006739467) (lf 3309875) (lf 127550328242184) (lf 1006739467)) (node (lf 65424633159703) (lf 918844288233209928) (lf 1153051256911921172) (lf 65424633159703)) (node (lf 118211661586583) (lf 7084369473998944649260) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 136354475212896) (lf 1974385) (lf 1974385))) (node (node (lf 1261056275651919880) (lf 3162467) (lf 1044942872669356040) (lf 1261056275651919880)) (node (lf 4362575925) (lf 1135039058432458864) (lf 1044925280483409956) (lf 4362575925)) (node (lf 6510338079) (lf 7896071250339426730030) (lf 6510338079) (lf 6510338079)) (node (lf 66528440148023) (lf 16844980236) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059377319) (lf 918821190502735902) (lf 17181376524) (lf 100617059377319)) (node (lf 11953940561512800755778) (lf 8265006123018195828766) (lf 130854232637520) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 136351522422836) (lf 16443613413) (lf 16443613413)) (node (lf 9445854497302006923448) (lf 1130534359360454692) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11142328850567594819598) (lf 864786796906020910) (lf 118753162035214) (lf 11142328850567594819598)) (node (lf 59928551710733) (lf 7379517376979811090472) (lf 1108019656671526992) (lf 59928551710733)) (node (lf 15906726059) (lf 138551351017536) (lf 15906726059) (lf 15906726059)) (node (lf 3187075) (lf 972886381565771846) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 138005084799056) (lf 1597573)) (node (lf 1974465) (lf 1008905279020367907) (lf 7305586274501646270484) (lf 1974465)) (node (lf 6376005647) (lf 9298059825442386935848) (lf 1153055660595642472) (lf 6376005647)) (node (lf 132507057873101) (lf 9298077857433082495048) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5570224147) (lf 3178821) (lf 1044916484389896200) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 13691805772) (lf 891795194960723990) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 8855337969871575646252) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986913395) (lf 9372063005305799114848) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459926) (lf 3228021) (lf 1062968266563715080) (lf 999903581552459926)) (node (lf 8523358271) (lf 9150341752166807830558) (lf 1044936279760633894) (lf 8523358271)) (node (lf 15101321433) (lf 131953073193006) (lf 15101321433) (lf 15101321433)) (node (lf 140204310421687) (lf 138005084798990) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416524455) (lf 1144001175226966046) (lf 675621309442588686) (lf 12416524455)) (node (lf 127007083520135) (lf 117658348077086) (lf 8560181070686570725444) (lf 127007083520135)) (node (lf 15638257831) (lf 9371810780636921724982) (lf 15638257831) (lf 15638257831)) (node (lf 9445872513900345131196) (lf 1071947981182058534) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 1130538761970434152) (lf 2483134469)) (node (lf 11363464594523139899412) (lf 1144014371850010678) (lf 8560036929110215540756) (lf 11363464594523139899412)) (node (lf 62127843418185) (lf 9298122875837170237480) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 9372062992111659581512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3359055) (lf 882795691481792520) (lf 1237015)) (node (lf 1116998273120780456) (lf 16107044899) (lf 9003074039953478221846) (lf 1116998273120780456)) (node (lf 1810635) (lf 9298122878036193493036) (lf 1810635) (lf 1810635)) (node (lf 68727597867109) (lf 16845832200) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24741763391493) (lf 3441021) (lf 127550328258572) (lf 24741763391493)) (node (lf 9371810785588483047582) (lf 7084333437505344225310) (lf 140748629082150) (lf 9371810785588483047582)) (node (lf 1990885) (lf 9298276001523035996206) (lf 1990885) (lf 1990885)) (node (lf 66528306077785) (lf 738675561106538518) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745452171) (lf 1080971124227833896) (lf 90165322481678) (lf 11745452171)) (node (lf 57729259986953) (lf 9372026940224896368670) (lf 972886377069412422) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 136351656640566) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099733975230) (lf 129754721378412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 140754334629998) (lf 4764852231)) (node (lf 103915996881045) (lf 1008911880586788928) (lf 1044916484390387732) (lf 103915996881045)) (node (lf 65426781003799) (lf 8264925065921484406828) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192090799) (lf 9150666036628746534988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 3359067) (lf 140748628738056) (lf 118209782145159)) (node (lf 1564851) (lf 1080981565829988419) (lf 140749837729828) (lf 1564851)) (node (lf 794717) (lf 7084369475098456277038) (lf 794717) (lf 794717)) (node (lf 1135043461982863588) (lf 138005084798984) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8412526037914533249156) (lf 774708756708950046) (lf 1044925280483049484) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 8855247890182446678046) (lf 1062957276547874884) (lf 17248559289)) (node (lf 7047258181) (lf 9150485879449511854132) (lf 7047258181) (lf 7047258181)) (node (lf 141303956283577) (lf 138001058660388) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15906349229) (lf 13087637548) (lf 127555697704974) (lf 15906349229)) (node (lf 1044953874296258756) (lf 95668786282536) (lf 1098997064119550032) (lf 1044953874296258756)) (node (lf 136904835670185) (lf 9371846814931498893376) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304224686305) (lf 1130531062973005892) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 5167489035) (lf 3408183) (lf 91262015356936) (lf 5167489035)) (node (lf 11437512780695877238806) (lf 13423370312) (lf 738672807629848598) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 8855256905078282829868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722695761) (lf 138554572243056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302683) (lf 3342691) (lf 140750642249736) (lf 1302683)) (node (lf 4094074925) (lf 1135043456478969976) (lf 1107975676206120996) (lf 4094074925)) (node (lf 1040479) (lf 9298023799943902789678) (lf 1040479) (lf 1040479)) (node (lf 69826975162455) (lf 138004682096652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005875298439) (lf 10940039198) (lf 108857020432396) (lf 127005875298439)) (node (lf 125907840344261) (lf 9371810767442782191646) (lf 1044953873154637912) (lf 125907840344261)) (node (lf 16443547813) (lf 9298122882434240004148) (lf 16443547813) (lf 16443547813)) (node (lf 1040507) (lf 1130538757407031332) (lf 1040507) (lf 1040507))) (node (node (lf 16040452263) (lf 11677319203) (lf 135247849717774) (lf 16040452263)) (node (lf 59928551661581) (lf 9150404808059149271080) (lf 1153049062452035672) (lf 59928551661581)) (node (lf 1941613) (lf 9150548936441364922432) (lf 1941613) (lf 1941613)) (node (lf 3260675) (lf 1062958374113345606) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 17181925456) (lf 1597575)) (node (lf 3691405331) (lf 864791194952532022) (lf 8781325800401094754324) (lf 3691405331)) (node (lf 6375923727) (lf 8265060171711282511912) (lf 9076897092324469669996) (lf 6375923727)) (node (lf 139104396091621) (lf 136352864600136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3293509) (lf 738672804676943880) (lf 14161207443)) (node (lf 106115288719541) (lf 1117004870861127756) (lf 972859988790345750) (lf 106115288719541)) (node (lf 136354006221000) (lf 7896125292435443646508) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986896947) (lf 9372081032898448162936) (lf 7986896947) (lf 7986896947))) (node (node (lf 15033958558) (lf 3252619) (lf 1062977062656868360) (lf 15033958558)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 882796791798988838) (lf 4228243487)) (node (lf 17248821469) (lf 8265105211006091182126) (lf 17248821469) (lf 17248821469)) (node (lf 140204310192311) (lf 698140415546802196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637749925) (lf 783718705078321192) (lf 972858889278226446) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 138549069316126) (lf 1062957271447371844) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 9150485880549023481910) (lf 16577781959) (lf 16577781959)) (node (lf 2089087) (lf 140748629696550) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 1130534364192292972) (lf 4630814725)) (node (lf 101716973740197) (lf 900827140743299136) (lf 891813891221798932) (lf 101716973740197)) (node (lf 7718232147) (lf 9371954888128416448552) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574823) (lf 131955086458956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3691241495) (lf 3211601) (lf 1044925280483049480) (lf 3691241495)) (node (lf 499755) (lf 16644333688) (lf 7231871364596804927524) (lf 499755)) (node (lf 1827019) (lf 9298167914032467279916) (lf 1827019) (lf 1827019)) (node (lf 112434676557187077582389300) (lf 138001997414408) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414894044227608610) (lf 3359103) (lf 738671705165299724) (lf 88255274414894044227608610)) (node (lf 175926223028284) (lf 7895990176750040891422) (lf 8707908129171172032550) (lf 175926223028284)) (node (lf 1990887) (lf 7527091336166825705524) (lf 1990887) (lf 1990887)) (node (lf 1693419988130267224) (lf 85222218137622) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1417261) (lf 783720904101576748) (lf 1071946878649925646) (lf 1417261)) (node (lf 57730333745221) (lf 6420241649148895789096) (lf 140750776565830) (lf 57730333745221)) (node (lf 108807751488355205487591464) (lf 8855401025763917086774) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002353) (lf 134152767889524) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 939622408) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 1116998271643877440) (lf 8560262109091584475156) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 9371729710346070769708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 9372062994310682837068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 3318163) (lf 118759604551688) (lf 963870385950048390)) (node (lf 1466539) (lf 1144031964036055126) (lf 9002893903664964468772) (lf 1466539)) (node (lf 15101305037) (lf 8264961095818015064110) (lf 15101305037) (lf 15101305037)) (node (lf 1135041812513980596) (lf 17181925384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 25841275035655) (lf 783713201077731358) (lf 882796790993436684) (lf 25841275035655)) (node (lf 581699) (lf 7527091324072197799966) (lf 1044943977549987910) (lf 581699)) (node (lf 7315693605) (lf 8265060178308352278580) (lf 7315693605) (lf 7315693605)) (node (lf 141303956185305) (lf 90170356006948) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 25841409253391) (lf 1008913530458210348) (lf 107757508788238) (lf 25841409253391)) (node (lf 127557845983430) (lf 9150368779262130241576) (lf 1071984262045827152) (lf 127557845983430)) (node (lf 9150634525732254580904) (lf 8855355995265201438784) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141303956250817) (lf 1130534361507938372) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9887797121270128132100) (lf 3391803) (lf 5368823816) (lf 9887797121270128132100)) (node (lf 101717107957911) (lf 1008916274136809507) (lf 8560036930209727168534) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 7527136367765052981292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792527921232) (lf 139654889193596) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 156134677839884) (lf 3309929) (lf 1062958370958917640) (lf 156134677839884)) (node (lf 8389107757) (lf 1144052856904466556) (lf 1153040262869221412) (lf 8389107757)) (node (lf 17114603743) (lf 8855337970971087274030) (lf 17114603743) (lf 17114603743)) (node (lf 113039213253971786519593014) (lf 12349300750) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8486322021408760414342) (lf 963857187447791646) (lf 127550328799244) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 8265042151815214858270) (lf 140751985377368) (lf 918844288368394372)) (node (lf 7986815079) (lf 9298167918430513791028) (lf 7986815079) (lf 7986815079)) (node (lf 2056427) (lf 138001058676774) (lf 2056427) (lf 2056427))) (node (node (lf 12953444525) (lf 963865983540813870) (lf 140751984590862) (lf 12953444525)) (node (lf 130305886871749) (lf 7896071247040891846696) (lf 1153051261475323992) (lf 130305886871749)) (node (lf 68726792478797) (lf 9150593972437638709312) (lf 68726792478797) (lf 68726792478797)) (node (lf 3350935) (lf 1130537660177088582) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 118757658394704) (lf 548871)) (node (lf 1974447) (lf 1135014320159031342) (lf 140753326931982) (lf 1974447)) (node (lf 129757137707210) (lf 9371810772940340330536) (lf 1153056759033544792) (lf 129757137707210)) (node (lf 62129722466349) (lf 9372026958916594040896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154239495) (lf 3375425) (lf 17179983880) (lf 3154239495)) (node (lf 135802102669463) (lf 1135017065582231619) (lf 1044936278686892054) (lf 135802102669463)) (node (lf 5973401673) (lf 9150449846254446313516) (lf 5973401673) (lf 5973401673)) (node (lf 17248952559) (lf 9298239994716249522262) (lf 17248952559) (lf 17248952559))) (node (node (lf 1288063580368977934) (lf 3285391) (lf 127550328799240) (lf 1288063580368977934)) (node (lf 16980091061) (lf 7084306415907579953182) (lf 9076861023945032040484) (lf 16980091061)) (node (lf 1843297) (lf 8265060175009817395246) (lf 1843297) (lf 1843297)) (node (lf 140204444672231) (lf 10402529294) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112241161) (lf 1080971123556745246) (lf 1071975465952673804) (lf 57727112241161)) (node (lf 5839069255) (lf 112160789856286) (lf 1108015263054217324) (lf 5839069255)) (node (lf 7449927719) (lf 9298276004821570879540) (lf 7449927719) (lf 7449927719)) (node (lf 114852565098911132447113276) (lf 137999850012710) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 1130538760896692312) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 963870386754863158) (lf 8560027921910960783380) (lf 16308936883)) (node (lf 12322920488879407054862) (lf 123156577386536) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127590573) (lf 8855446071655795523656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 434197) (lf 3293511) (lf 972859988789870600) (lf 434197)) (node (lf 136902151184565) (lf 14362632278) (lf 140747555340310) (lf 136902151184565)) (node (lf 761931) (lf 123156845821996) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 85222083428360) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 3449251) (lf 1108015258624950280) (lf 417827)) (node (lf 17114341567) (lf 7895981169550786134046) (lf 8781541983078813581350) (lf 17114341567)) (node (lf 827459) (lf 8855446057362144362542) (lf 827459) (lf 827459)) (node (lf 9150697582724241866934) (lf 138001058529300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154485291) (lf 918841537642201128) (lf 972859988789870606) (lf 3154485291)) (node (lf 57729259987013) (lf 9298122870339612098590) (lf 8707836088069808390212) (lf 57729259987013)) (node (lf 66528037642343) (lf 8265060179407863906358) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093884496544365527102) (lf 138001998348358) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3195173) (lf 140754334613612) (lf 1105927)) (node (lf 134702322573461) (lf 12886237248) (lf 1071957876316946452) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 9372062974519473537064) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523735147) (lf 8855401037858544992332) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832447049751) (lf 3293523) (lf 882796790993436680) (lf 47832447049751)) (node (lf 417835) (lf 16913031292) (lf 8781397866791225835556) (lf 417835)) (node (lf 1728667) (lf 9298276000423524368428) (lf 1728667) (lf 1728667)) (node (lf 139104933028083) (lf 127553751547912) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125906229469349) (lf 3506559) (lf 82468740972556) (lf 125906229469349)) (node (lf 1581247) (lf 9371729702649489375262) (lf 1153051258119880742) (lf 1581247)) (node (lf 1925283) (lf 8265006135112823734324) (lf 1925283) (lf 1925283)) (node (lf 141303956299993) (lf 1071941933532561430) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11068532865973856059428) (lf 864785697394393132) (lf 891803990382395406) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 8264916056523206393896) (lf 8781695123058330501190) (lf 57729796874249)) (node (lf 136904835915945) (lf 9298239977124063477814) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304358969537) (lf 17181925560) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2751537157) (lf 3506479) (lf 108856348868616) (lf 2751537157)) (node (lf 1499191) (lf 1144021520621748288) (lf 1153049057888632852) (lf 1499191)) (node (lf 135804250415303) (lf 8264952087519248678956) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788374702) (lf 138552827412566) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5972877321) (lf 3490145) (lf 891820483057057800) (lf 5972877321)) (node (lf 2056347) (lf 1144037461594194016) (lf 9002902910864219226148) (lf 2056347)) (node (lf 6510338135) (lf 7379562416274619760686) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511271) (lf 107762541953036) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88859811084653856798556166) (lf 878307491057238046) (lf 12348686348) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 7379562407478526738462) (lf 118759604551760) (lf 1663171)) (node (lf 16443580645) (lf 117659824472116) (lf 16443580645) (lf 16443580645)) (node (lf 9445854497302812360888) (lf 1062939682415673380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11142328850567594852390) (lf 1144008874291871788) (lf 1071965570347876366) (lf 11142328850567594852390)) (node (lf 15772246155) (lf 8264952085320225423400) (lf 1108015258624950352) (lf 15772246155)) (node (lf 7315742763) (lf 123158187999296) (lf 7315742763) (lf 7315742763)) (node (lf 9482770504547611443392) (lf 140754334285892) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 138004547862608) (lf 1138821)) (node (lf 1974445) (lf 12080930868) (lf 6124994653782087483412) (lf 1974445)) (node (lf 7449747527) (lf 8265042157312772997160) (lf 1153051262549065832) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 112163608428616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3506497) (lf 101165002031112) (lf 1543675923)) (node (lf 135801968320663) (lf 13690830883) (lf 7969876227838769135638) (lf 135801968320663)) (node (lf 8120901705) (lf 109962706092076) (lf 8120901705) (lf 8120901705)) (node (lf 17248952553) (lf 9298240000213807661152) (lf 17248952553) (lf 17248952553))) (node (node (lf 10551960982613777367054) (lf 3482023) (lf 135247849717768) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 7895963155152276619294) (lf 891813892429758502) (lf 4362592311)) (node (lf 1585320401457348688) (lf 9371864819434403758126) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 129752774836238) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1333122667058069512) (lf 1134993975838007326) (lf 1108015258624950284) (lf 1333122667058069512)) (node (lf 98531217821732469624815622) (lf 9150503881753393463326) (lf 140753998643318) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 8855301946572114755638) (lf 16040927463) (lf 16040927463)) (node (lf 141304224653501) (lf 1130531060959739942) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 1130533264412213352) (lf 2483101701)) (node (lf 1482805) (lf 1116992774085738550) (lf 828753600833699860) (lf 1482805)) (node (lf 6510223433) (lf 139649252048936) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167084) (lf 9298239987019668127816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966046916740) (lf 3457357) (lf 140747554865160) (lf 98966046916740)) (node (lf 9150449853405433594024) (lf 15033720928) (lf 1153040261929697302) (lf 9150449853405433594024)) (node (lf 12765696389844770111562) (lf 139649520484396) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 68727597867123) (lf 91269867290632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1466531) (lf 3375485) (lf 91262015356940) (lf 1466531)) (node (lf 12819226783) (lf 9297933719155262193694) (lf 1062940778772955174) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9150666020136072118318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440393833) (lf 1044920335634071572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745468587) (lf 1008898686447255592) (lf 101166075904014) (lf 11745468587)) (node (lf 44535120453641) (lf 9371954882630858309662) (lf 8781713136357328388164) (lf 44535120453641)) (node (lf 66528037642281) (lf 117659958689846) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358887615) (lf 138003206307928) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1130538762373087342) (lf 4764803079)) (node (lf 101716973625493) (lf 963875879145463872) (lf 8707745989688981749780) (lf 101716973625493)) (node (lf 48934106488855) (lf 7527055302971760164908) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927727) (lf 9150593979034708475980) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 3424599) (lf 1044926379994693640) (lf 100615985488007)) (node (lf 1548459) (lf 1008923975214694486) (lf 972878685588357156) (lf 1548459)) (node (lf 1810525) (lf 7527082325669036064814) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 130852286480392) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6641602578041397330052) (lf 1597475) (lf 882795691481792524) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 98966650126366) (lf 891820490707484740) (lf 17248559293)) (node (lf 1876069) (lf 109963242962996) (lf 1876069) (lf 1876069)) (node (lf 136905775325369) (lf 747687708499165220) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 130303739125925) (lf 918841537910636588) (lf 1098969576328445966) (lf 130303739125925)) (node (lf 128106595147973) (lf 7084333443002902364200) (lf 1044953867785797712) (lf 128106595147973)) (node (lf 136905372803273) (lf 8265042170506912530496) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304224751857) (lf 138001863278660) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2885787659) (lf 3391797) (lf 17179967496) (lf 2885787659)) (node (lf 11437260579116744491030) (lf 13422362659) (lf 1153055654958497812) (lf 11437260579116744491030)) (node (lf 122609976533143) (lf 7527091331768779194412) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946281) (lf 138553498501216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533648916) (lf 3195235) (lf 1062957271447273480) (lf 153937533648916)) (node (lf 4362575917) (lf 1135039055815114819) (lf 1062939679261327396) (lf 4362575917)) (node (lf 778327) (lf 8265006131814288850990) (lf 778327) (lf 778327)) (node (lf 69826975260759) (lf 138004279394316) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875314855) (lf 918821190502998046) (lf 972885277557686284) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 8855301933377975222302) (lf 134152767570000) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 139650057355316) (lf 15906676933) (lf 15906676933)) (node (lf 9445854496202495295672) (lf 1098968479434702884) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11745452199) (lf 878307492130979886) (lf 127550328799246) (lf 11745452199)) (node (lf 59928820162629) (lf 100066832859176) (lf 8707908156658962727000) (lf 59928820162629)) (node (lf 16040943819) (lf 139650862661696) (lf 16040943819) (lf 16040943819)) (node (lf 3195139) (lf 1130522267014070342) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 138005219033168) (lf 1138823)) (node (lf 1080969475363537064) (lf 1008905283517022260) (lf 675621313334919188) (lf 1080969475363537064)) (node (lf 7449747471) (lf 9371846801737359360040) (lf 1153056760107286632) (lf 7449747471)) (node (lf 139104127639757) (lf 117661166649416) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3195205) (lf 1062930883167813640) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 963882476215304259) (lf 7969885235038023893014) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 9298059827641410191404) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852679251) (lf 9372081019704308629600) (lf 7852679251) (lf 7852679251))) (node (node (lf 1581215) (lf 3277173) (lf 1071975465952673800) (lf 1581215)) (node (lf 4228309039) (lf 9297915704756752678942) (lf 1062950678270148646) (lf 4228309039)) (node (lf 17248821471) (lf 136351119769646) (lf 17248821471) (lf 17248821471)) (node (lf 135805995245751) (lf 138005219033102) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637749927) (lf 1144021518340046878) (lf 738671705165299726) (lf 15637749927)) (node (lf 1035945575462789314) (lf 123155906297886) (lf 1153030369411907652) (lf 1035945575462789314)) (node (lf 16577847527) (lf 109963377180726) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345000124) (lf 1130534359494672422) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 140753058881640) (lf 4630618117)) (node (lf 11363716799950764785700) (lf 1144014369366499382) (lf 8781397857995132813332) (lf 11363716799950764785700)) (node (lf 62128917192781) (lf 8855446054063609479208) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 9372081006510169096264) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080563219) (lf 3408207) (lf 891802890870751240) (lf 2080563219)) (node (lf 1116998273120764072) (lf 16107462768) (lf 9076861016248450646038) (lf 1116998273120764072)) (node (lf 2056413) (lf 9371909854331165917228) (lf 2056413) (lf 2056413)) (node (lf 68727597867061) (lf 107762541953032) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 55528357437477) (lf 3473789) (lf 130849265795084) (lf 55528357437477)) (node (lf 1581121) (lf 7379481342685233922078) (lf 8560262118987189125158) (lf 1581121)) (node (lf 1876163) (lf 9372062977818008420398) (lf 1876163) (lf 1876163)) (node (lf 1693419988264583272) (lf 101165472858134) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15772016811) (lf 1116999921246863400) (lf 972867685371379726) (lf 15772016811)) (node (lf 48933703852101) (lf 9298275992726942973982) (lf 1044943972181082182) (lf 48933703852101)) (node (lf 108807751488355205487820840) (lf 138550679928886) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9445881521099197104318) (lf 138004548485228) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 140754334679156) (lf 2617434119)) (node (lf 134702859460773) (lf 1080969474624847936) (lf 1062930883168305172) (lf 134702859460773)) (node (lf 65426780905495) (lf 8855220876281263800364) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735783) (lf 9298239989218691383372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 819742003734659206) (lf 3391835) (lf 107764488110088) (lf 819742003734659206)) (node (lf 1564843) (lf 1117010366271782998) (lf 7305793448880598712356) (lf 1564843)) (node (lf 8389369933) (lf 7527091332868290822190) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 135250333057032) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 774706001822973982) (lf 1062939679260966924) (lf 8412526040113556504708)) (node (lf 2105537) (lf 9297969747952281223198) (lf 140750643200068) (lf 2105537)) (node (lf 7047258149) (lf 9371846808334429126708) (lf 7047258149) (lf 7047258149)) (node (lf 136905641238745) (lf 882795697320525860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 130304812884133) (lf 963864889196724268) (lf 130854232637454) (lf 130304812884133)) (node (lf 118760746303684) (lf 7895990182247599030312) (lf 1108004263508508752) (lf 118760746303684)) (node (lf 9150666052579048063176) (lf 112163071557696) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304224686273) (lf 1062957274601717828) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 3020005381) (lf 3424567) (lf 12348145672) (lf 3020005381)) (node (lf 11437512784544503480342) (lf 963880277192015907) (lf 8560027923010472411158) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 9150404810258172526636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792662171752) (lf 139654083887216) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1269907) (lf 3178857) (lf 108857020432392) (lf 1269907)) (node (lf 499765) (lf 1135043458626453624) (lf 140748494864420) (lf 499765)) (node (lf 778271) (lf 9371810776238875213870) (lf 778271) (lf 778271)) (node (lf 69826975162423) (lf 17181925388) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6715398561535624495238) (lf 10603749406) (lf 1044943972181000204) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 7527172388865490616350) (lf 1062968271664152664) (lf 112713432342661)) (node (lf 15369543845) (lf 9371909858729212428340) (lf 15369543845) (lf 15369543845)) (node (lf 2072827) (lf 140748495478820) (lf 2072827) (lf 2072827))) (node (node (lf 16040583343) (lf 11677491246) (lf 17180524558) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 7379562412976084877352) (lf 8781713147352444665944) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 9298122889031309770816) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293443) (lf 1130533262130511942) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 1044953871208480856) (lf 1204363)) (node (lf 7717969971) (lf 878307492667850806) (lf 6125057704176870785044) (lf 7717969971)) (node (lf 7449665551) (lf 9150503887250951602216) (lf 1153056760375722092) (lf 7449665551)) (node (lf 132507057823949) (lf 138551887888456) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 747680004065902600) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 1135019267223158860) (lf 1044917583902015510) (lf 101717107974313)) (node (lf 1117015867454570696) (lf 8265060173910305767468) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577896691) (lf 10401972232) (lf 16577896691) (lf 16577896691))) (node (node (lf 1335331) (lf 3277175) (lf 1071984262045827080) (lf 1335331)) (node (lf 8523341871) (lf 7084324430306089467934) (lf 8560172046994641551398) (lf 8523341871)) (node (lf 17248821465) (lf 8855401021365870575662) (lf 17248821465) (lf 17248821465)) (node (lf 135805189939383) (lf 738675560972320788) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 128105521160357) (lf 864783498371137576) (lf 1044916484389896206) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 139648580960286) (lf 1071964470836330564) (lf 1035945575395639430)) (node (lf 16577781927) (lf 9298059833138968330294) (lf 16577781927) (lf 16577781927)) (node (lf 69826975227999) (lf 140754334040102) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 1130537662727225452) (lf 11074183301)) (node (lf 101716973740181) (lf 918839882200645667) (lf 101165002522644) (lf 101716973740181)) (node (lf 12470512451469747699730) (lf 9150666016837537234984) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584211047) (lf 136353133035596) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838725143) (lf 3244369) (lf 1062939679260966920) (lf 5838725143)) (node (lf 1007677) (lf 16643981379) (lf 7305658340891777351716) (lf 1007677)) (node (lf 2056415) (lf 9371954890327439704108) (lf 2056415) (lf 2056415)) (node (lf 13724936103172250681396) (lf 10402529288) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 88255274378863047984037892) (lf 3383707) (lf 882786895388639244) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 8264925058224903012382) (lf 8781695105466144456742) (lf 175926223028284)) (node (lf 1892547) (lf 8264961099116549947444) (lf 1892547) (lf 1892547)) (node (lf 136905775554793) (lf 972862741730230294) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 24741897609229) (lf 819749701120606252) (lf 1098968476816801806) (lf 24741897609229)) (node (lf 48933166948361) (lf 6641602578033813061672) (lf 8560262136579375169606) (lf 48933166948361)) (node (lf 108807751488355205353373736) (lf 9150548930943806783542) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304359002337) (lf 138005085356148) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 81365202731016) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1135012670153392192) (lf 8781623037976501747732) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 7084360466799689891884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773452463) (lf 9372081008709192351820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851398) (lf 3375457) (lf 127555697704968) (lf 963870386419851398)) (node (lf 1466523) (lf 1144031961552699459) (lf 891802891542118436) (lf 1466523)) (node (lf 16980386013) (lf 8855256906177794457646) (lf 16980386013) (lf 16980386013)) (node (lf 1135043461982748852) (lf 137998641561612) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 56628003282983) (lf 810737553727979550) (lf 891803990382395404) (lf 56628003282983)) (node (lf 614467) (lf 100066161770526) (lf 1062958376059502662) (lf 614467)) (node (lf 7852564549) (lf 8855355988668131672116) (lf 7852564549) (lf 7852564549)) (node (lf 141303956185273) (lf 137999715794980) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 61026049810471) (lf 1080971124496269356) (lf 1071964470836232206) (lf 61026049810471)) (node (lf 127557845983428) (lf 9297942731852075089960) (lf 1099005860212703312) (lf 127557845983428)) (node (lf 9150666052579047833768) (lf 9150503900445091135552) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 9482770506747171700960) (lf 1130537660042870852) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 25840603750411) (lf 3440955) (lf 118753161494536) (lf 25840603750411)) (node (lf 105015777091751) (lf 1080973872671359048) (lf 8707610882799672016918) (lf 105015777091751)) (node (lf 1777753) (lf 105564659515436) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 8855446079352376918102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156136825323532) (lf 3342697) (lf 1071965570347876360) (lf 156136825323532)) (node (lf 1024061) (lf 6346436652957855711262) (lf 8707908128071660404772) (lf 1024061)) (node (lf 15101321375) (lf 9298059828740921819182) (lf 15101321375) (lf 15101321375)) (node (lf 113038991888536552793096246) (lf 16845832206) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486322024707295297670) (lf 963877533244899358) (lf 130849266335756) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 8855337962174994251806) (lf 1062977067757174888) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 9371954894725486215220) (lf 7047274567) (lf 7047274567)) (node (lf 2072701) (lf 1130511269750145062) (lf 2072701) (lf 2072701))) (node (node (lf 1433773) (lf 1008901984982138926) (lf 1062977062656868366) (lf 1433773)) (node (lf 130306960629957) (lf 8265006128515753967656) (lf 9003083083436616695896) (lf 130306960629957)) (node (lf 68726792478765) (lf 9298167925027583557696) (lf 68726792478765) (lf 68726792478765)) (node (lf 3416479) (lf 1130538759688732742) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548875) (lf 3383707) (lf 138003205521488) (lf 548875)) (node (lf 1417385) (lf 1144009973803499566) (lf 1108016358136594446) (lf 1417385)) (node (lf 1062970472097464516) (lf 7527172394363048755240) (lf 8781713156148537688168) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 9298276011418640646208) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3154370575) (lf 3408193) (lf 675621309442588680) (lf 3154370575)) (node (lf 100617327796375) (lf 1135017070347386952) (lf 1062950677196406806) (lf 100617327796375)) (node (lf 8120901719) (lf 9298023798844391161900) (lf 8120901719) (lf 8120901719)) (node (lf 141303419347177) (lf 9372026971011221946454) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1288081172555022350) (lf 3375473) (lf 129749620490248) (lf 1288081172555022350)) (node (lf 16980091053) (lf 7379454321087469649950) (lf 1153051257985663012) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 8855355985369596788782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672215) (lf 16844980238) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727112224777) (lf 1116982328389730334) (lf 140751984590860) (lf 57727112224777)) (node (lf 6912925767) (lf 7896125284738862252062) (lf 140753327554668) (lf 6912925767)) (node (lf 7986798663) (lf 7527136373262611120182) (lf 7986798663) (lf 7986798663)) (node (lf 141304224719085) (lf 972868789379727398) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3424537) (lf 140751984877656) (lf 1089541)) (node (lf 16308953267) (lf 963877534855512118) (lf 8707601874500905631764) (lf 16308953267)) (node (lf 5436448841) (lf 131952670539816) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 9150593976835685220424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 98966046916740) (lf 3342663) (lf 1044917583901540360) (lf 98966046916740)) (node (lf 136901614280873) (lf 14362001475) (lf 8560262110191096102934) (lf 136901614280873)) (node (lf 1007709) (lf 131952938975276) (lf 1007709) (lf 1007709)) (node (lf 16309182643) (lf 85222217662472) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351843) (lf 3539321) (lf 140753326931976) (lf 1351843)) (node (lf 12819292335) (lf 8264916051025648255006) (lf 9002902911963730853926) (lf 12819292335)) (node (lf 827427) (lf 9150593962542034059310) (lf 827427) (lf 827427)) (node (lf 9372063017957162926262) (lf 85222083919892) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7181017131) (lf 11275624488) (lf 1071939182068416526) (lf 7181017131)) (node (lf 40136939708425) (lf 9371909846634584522782) (lf 8781623064364780814404) (lf 40136939708425)) (node (lf 66528037642341) (lf 8855355989767643299894) (lf 66528037642341) (lf 66528037642341)) (node (lf 115457101795695841518534718) (lf 12349300816) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1099009161364930670) (lf 1006706695)) (node (lf 103916265447589) (lf 12885450816) (lf 140749837598740) (lf 103916265447589)) (node (lf 1761367) (lf 6641611587432091074604) (lf 1761367) (lf 1761367)) (node (lf 69826438324271) (lf 9150548943038434689100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488019) (lf 3342675) (lf 891803990382395400) (lf 100615985488019)) (node (lf 11585104751533025017898) (lf 17046986878) (lf 1153012775078117412) (lf 11585104751533025017898)) (node (lf 2056395) (lf 9372062976718496792620) (lf 2056395) (lf 2056395)) (node (lf 136905641320629) (lf 138004279394312) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413499013) (lf 3539327) (lf 972859988789870604) (lf 99517413499013)) (node (lf 17248559295) (lf 7084360459103108497438) (lf 1153052357631524902) (lf 17248559295)) (node (lf 1990851) (lf 8855301945472603127860) (lf 1990851) (lf 1990851)) (node (lf 141303956299961) (lf 1098963531296833558) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11068532865973856059404) (lf 878307491996762156) (lf 91264834125838) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 9150359772062875484200) (lf 1153049061244076102) (lf 57730333745161)) (node (lf 136905372803301) (lf 7527172407557188288576) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358904033) (lf 891820488761327684) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4899282953) (lf 3522863) (lf 5368807432) (lf 4899282953)) (node (lf 65424633258023) (lf 918844280247222307) (lf 8781713109969049321492) (lf 65424633258023)) (node (lf 119311441649815) (lf 8855247897879028072492) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788341934) (lf 139652339056726) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972860937) (lf 3514795) (lf 107757508788232) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 1144037463741677664) (lf 1153030367264423972) (lf 9224227824150015983770)) (node (lf 794719) (lf 7527136368864564609070) (lf 794719) (lf 794719)) (node (lf 69827109511255) (lf 138001863180300) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811120682653817520134) (lf 900806791725080606) (lf 127555697704972) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7527136360068471586846) (lf 127555697705040) (lf 1728707)) (node (lf 15638241477) (lf 123157382692916) (lf 15638241477) (lf 15638241477)) (node (lf 9445854497302812229816) (lf 1130533259848810532) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11142328842320922066958) (lf 1144021519279570988) (lf 1107994367903711246) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 9371756729744811786280) (lf 140753326932048) (lf 1053954476615417994)) (node (lf 16040960235) (lf 131954281152576) (lf 16040960235) (lf 16040960235)) (node (lf 9482761497348356702400) (lf 108862053679174) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 130852286480464) (lf 1204357)) (node (lf 1581225) (lf 12080144436) (lf 828744804740546580) (lf 1581225)) (node (lf 5436399631) (lf 8855337967672552390696) (lf 9076870068527682142312) (lf 5436399631)) (node (lf 110016824868412175078228012) (lf 8265060189303468556360) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3422724115) (lf 3522881) (lf 882786895388639240) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 13691543628) (lf 8560172038198548529174) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 7896107278036934131756) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153054011731837160) (lf 9372026976508780085344) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12819095703) (lf 3178869) (lf 17180524552) (lf 12819095703)) (node (lf 4362592303) (lf 8264898036627138740254) (lf 101166210482214) (lf 4362592303)) (node (lf 1585320401457315920) (lf 117659421818926) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775308983) (lf 130852286480398) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11342766245) (lf 1135014319085289502) (lf 140753326931980) (lf 11342766245)) (node (lf 127008023060679) (lf 9298077834343338311710) (lf 891820483728162884) (lf 127008023060679)) (node (lf 16577798375) (lf 9150449851752004452406) (lf 16577798375) (lf 16577798375)) (node (lf 139104664527037) (lf 1062940781927301158) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 1071984265065775208) (lf 4630585349)) (node (lf 64324987412517) (lf 1135007172595253302) (lf 7231871355800711905300) (lf 64324987412517)) (node (lf 7583965257) (lf 8855401018067335692328) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 9372026963314640552008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 98966046916740) (lf 3490125) (lf 747687700647411720) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 15033172035) (lf 8707908120375079010326) (lf 1116998273120780468)) (node (lf 1827037) (lf 8855401020266358947884) (lf 1827037) (lf 1827037)) (node (lf 66528306159669) (lf 137999849668616) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1351717) (lf 3391869) (lf 108856348885004) (lf 1351717)) (node (lf 17114325167) (lf 9371720695450234617886) (lf 1071947978161913894) (lf 17114325167)) (node (lf 1892581) (lf 9298239972726016966702) (lf 1892581) (lf 1892581)) (node (lf 66528440393817) (lf 1071941933398343700) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11611234443) (lf 1008913530189774888) (lf 882795691481792526) (lf 11611234443)) (node (lf 57730333745223) (lf 9150666011339979096094) (lf 9076861041537218084932) (lf 57730333745223)) (node (lf 62129453998121) (lf 123157516910646) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106334) (lf 127555698122856) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 140753461534830) (lf 1543626759)) (node (lf 134702591025317) (lf 963877535526600768) (lf 8707754996888236507156) (lf 134702591025317)) (node (lf 65426915254295) (lf 95669054717996) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523735087) (lf 9298167931624653324364) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532423) (lf 3490135) (lf 1062940778772611080) (lf 118208171532423)) (node (lf 1548443) (lf 1008923977362178134) (lf 1044936279626416164) (lf 1548443)) (node (lf 6510321741) (lf 98967723868206) (lf 6510321741) (lf 6510321741)) (node (lf 136905641205941) (lf 138004682096648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113757855906) (lf 136350381572163) (lf 891802890870751244) (lf 8412526040113757855906)) (node (lf 1581241) (lf 7896017198347805163550) (lf 107764488208452) (lf 1581241)) (node (lf 7315726437) (lf 7896107282434980642868) (lf 7315726437) (lf 7315726437)) (node (lf 141303956283625) (lf 1130494776941264932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684992677) (lf 11544059948) (lf 140748628738062) (lf 12684992677)) (node (lf 128107668906183) (lf 7379481348182792060968) (lf 1062968266563715152) (lf 128107668906183)) (node (lf 136905372803241) (lf 8855337980866691924032) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304224751841) (lf 972885282054144068) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 111062084173963) (lf 3424565) (lf 81365202747400) (lf 111062084173963)) (node (lf 11437512784544503578662) (lf 13423108168) (lf 6125057705276382412822) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 100067101294636) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946257) (lf 139653010145376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153937533648904) (lf 3260771) (lf 1071964470836232200) (lf 153937533648904)) (node (lf 532541) (lf 1135039060579942512) (lf 1071946878650286116) (lf 532541)) (node (lf 8523604055) (lf 8855301942174068244526) (lf 8523604055) (lf 8523604055)) (node (lf 69826975260727) (lf 129752774836236) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100617059360903) (lf 918841536971112478) (lf 1044942872669356044) (lf 100617059360903)) (node (lf 11953940559313576148996) (lf 9150449838557864919070) (lf 135252279214160) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 8265105214304626065460) (lf 15906676901) (lf 15906676901)) (node (lf 2056315) (lf 1130537657895387172) (lf 2056315) (lf 2056315))) (node (node (lf 16040452267) (lf 918829986595848227) (lf 129749620490254) (lf 16040452267)) (node (lf 44535388872717) (lf 7896026211044618059816) (lf 8781695132953935151192) (lf 44535388872717)) (node (lf 16040943787) (lf 8265105220901695832128) (lf 16040943787) (lf 16040943787)) (node (lf 3219847) (lf 1044943975603830854) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 17181139024) (lf 1204359)) (node (lf 1466419) (lf 1135006070465912884) (lf 8559964871516177481748) (lf 1466419)) (node (lf 5033746447) (lf 112161460944936) (lf 9076870070726705397868) (lf 5033746447)) (node (lf 139104127639725) (lf 123158724870216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 3227973) (lf 1071938082556772360) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1008918477656555596) (lf 8560181045397803286550) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 9371846803936382615596) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852679219) (lf 9298276037806919712880) (lf 7852679219) (lf 7852679219))) (node (node (lf 1843359) (lf 3309941) (lf 1098997064119549960) (lf 1843359)) (node (lf 4228309023) (lf 9371702681051725103134) (lf 1107986674543935526) (lf 4228309023)) (node (lf 141302345474265) (lf 138550143057966) (lf 141302345474265) (lf 141302345474265)) (node (lf 140204310323415) (lf 17181138958) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 128105521160359) (lf 878296496611885096) (lf 747678904554258446) (lf 128105521160359)) (node (lf 963880284776317062) (lf 131951999451166) (lf 972885277557784644) (lf 963880284776317062)) (node (lf 16040911047) (lf 7896107283534492270646) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513899808129212) (lf 1130537658029604902) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 140754334580840) (lf 2483200005)) (node (lf 11363716799950764785684) (lf 900825483422728227) (lf 1153012774004375572) (lf 11363716799950764785684)) (node (lf 62128917192777) (lf 9150593959243499175976) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 117661435084876) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 3457359) (lf 90165322481672) (lf 5838659603)) (node (lf 516157) (lf 16107044931) (lf 1153051257046138902) (lf 516157)) (node (lf 1810587) (lf 8855446056262632734764) (lf 1810587) (lf 1810587)) (node (lf 66528306044981) (lf 138001863180296) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139809902597) (lf 3506557) (lf 17179983884) (lf 29139809902597)) (node (lf 175926223028284) (lf 7527055295275178770462) (lf 8781623047872106397734) (lf 175926223028284)) (node (lf 1876131) (lf 9372080992216517935150) (lf 1876131) (lf 1876131)) (node (lf 1693419988264583256) (lf 138001058545686) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15771984011) (lf 1135014319756378152) (lf 1044925280483049486) (lf 15771984011)) (node (lf 57729796874309) (lf 9372062969021915398174) (lf 1062958370958999622) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 139650191573046) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9408965512754617893054) (lf 130854233006190) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 140753998405750) (lf 4764917767)) (node (lf 134702322458773) (lf 1080969471201927232) (lf 1071938082557263892) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 9150368781461153497132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192058031) (lf 9372026965513663807564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191810515078) (lf 3490139) (lf 108863999754248) (lf 963857191810515078)) (node (lf 1564827) (lf 1135024764781297750) (lf 882795692287361060) (lf 1564827)) (node (lf 761933) (lf 100067235512366) (lf 761933) (lf 761933)) (node (lf 1135043461982863540) (lf 138005219033096) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1368103) (lf 878296495940796446) (lf 1071946878649925644) (lf 1368103)) (node (lf 1597507) (lf 9371756724247253647390) (lf 108863999836230) (lf 1597507)) (node (lf 7852630117) (lf 112162266251316) (lf 7852630117) (lf 7852630117)) (node (lf 136905641238713) (lf 891802896575283236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1062952877763674276) (lf 1008900880973791267) (lf 17181376526) (lf 1062952877763674276)) (node (lf 127556839325892) (lf 8264925063722461151272) (lf 140751984590928) (lf 127556839325892)) (node (lf 9150666052579048063144) (lf 7896125303430559924288) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304224555201) (lf 1130533261996294212) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 5167489029) (lf 3506487) (lf 107756703039496) (lf 5167489029)) (node (lf 93696104730988573316399126) (lf 963880277192015939) (lf 8707601875600417259542) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 9297978762848117375020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792662171728) (lf 138555109113976) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269899) (lf 3211625) (lf 972886377069330440) (lf 1269899)) (node (lf 8389107765) (lf 1144050655733727352) (lf 8560262117887677497380) (lf 8389107765)) (node (lf 8523603999) (lf 109962840309806) (lf 8523603999) (lf 8523603999)) (node (lf 69826975031351) (lf 90170355646478) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322024707362447522) (lf 13087522846) (lf 1071965570347876364) (lf 8486322024707362447522)) (node (lf 125907840311429) (lf 109961766567966) (lf 1071975470918910040) (lf 125907840311429)) (node (lf 1892455) (lf 8855446060660679245876) (lf 1892455) (lf 1892455)) (node (lf 2089211) (lf 140754334023716) (lf 2089211) (lf 2089211))) (node (node (lf 1071961176664260774) (lf 13087653934) (lf 1044953867785797646) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 7527136365566029725736) (lf 9003074076237361938520) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 9371909865326282195008) (lf 62129722712141) (lf 62129722712141)) (node (lf 3318163) (lf 1071965573368102982) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3211535) (lf 1130531064315183192) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 918834390481076278) (lf 828752501322055700) (lf 92487031301390908245950482)) (node (lf 7449862159) (lf 9298077839840896450600) (lf 1153056760912593012) (lf 7449862159)) (node (lf 139104396091597) (lf 139651399532616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3162439) (lf 101165136265224) (lf 1220629)) (node (lf 136901614297269) (lf 1135019269370642508) (lf 1062931982679932950) (lf 136901614297269)) (node (lf 136354476007624) (lf 9150503889449974857772) (lf 136354476007624) (lf 136354476007624)) (node (lf 16443662547) (lf 16844423176) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 3309943) (lf 1099005860212703240) (lf 303139)) (node (lf 8523341855) (lf 7379472335485979164702) (lf 9002893904764476096550) (lf 8523341855)) (node (lf 1153045214564942040) (lf 9150548926545760272430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9372063017957968363734) (lf 747682760227078164) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637881001) (lf 900812295390167080) (lf 738672804676943886) (lf 15637881001)) (node (lf 1646665) (lf 8265105202209998159902) (lf 1107993268392165444) (lf 1646665)) (node (lf 15503777959) (lf 9371846809433940754486) (lf 15503777959) (lf 15503777959)) (node (lf 14093884496544902529118) (lf 107764488822852) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1108015261108060268) (lf 13221666949)) (node (lf 134702591025331) (lf 918839888039215168) (lf 972878684514615316) (lf 134702591025331)) (node (lf 16309215443) (lf 9298239969427482083368) (lf 16309215443) (lf 16309215443)) (node (lf 8523751535) (lf 138552156323916) (lf 8523751535) (lf 8523751535))) (node (node (lf 5838659591) (lf 3293521) (lf 1071946878649925640) (lf 5838659591)) (node (lf 516147) (lf 16644595832) (lf 747687703466000420) (lf 516147)) (node (lf 1826971) (lf 9150666019036560490540) (lf 1826971) (lf 1826971)) (node (lf 13724918087124272316468) (lf 16844980232) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88255274414891845003001860) (lf 3408255) (lf 81369229328396) (lf 88255274414891845003001860)) (node (lf 21475369022) (lf 8855220868584682405918) (lf 1153049059096592422) (lf 21475369022)) (node (lf 1892515) (lf 7527136372163099492404) (lf 1892515) (lf 1892515)) (node (lf 136905775554777) (lf 1044920335768289302) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 59926403964941) (lf 819749694678155308) (lf 140748494503950) (lf 59926403964941)) (node (lf 57729259970569) (lf 7084324435803647606824) (lf 8707836089169320017990) (lf 57729259970569)) (node (lf 136905372803303) (lf 9371909859828724056118) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304359002305) (lf 135252279517302) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 90162369495048) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1135012667535679552) (lf 1153040261795479572) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 7527082324569524437036) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144046262788374758) (lf 123159664394326) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7896026205551422750854) (lf 3408225) (lf 129754720993288) (lf 7896026205551422750854)) (node (lf 2056371) (lf 1080987066810892384) (lf 7969885242734605287460) (lf 2056371)) (node (lf 16980353229) (lf 9150404811357684154414) (lf 16980353229) (lf 16980353229)) (node (lf 2023543) (lf 90170355646476) (lf 2023543) (lf 2023543))) (node (node (lf 30239724199943) (lf 810734798842003486) (lf 1044926379994693644) (lf 30239724199943)) (node (lf 680003) (lf 8264961087021922041886) (lf 1071965575314260038) (lf 680003)) (node (lf 7852564517) (lf 9150503893848021368884) (lf 7852564517) (lf 7852564517)) (node (lf 141303956054201) (lf 972867689868099620) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 34637770711055) (lf 1116999921515298860) (lf 108857020432398) (lf 34637770711055)) (node (lf 630859) (lf 9371729708147047514152) (lf 140753058463824) (lf 630859)) (node (lf 9150666052578913616040) (lf 9298077853035035983936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 9482770506747171700928) (lf 1130538759554515012) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 2080497675) (lf 3473723) (lf 127550328258568) (lf 2080497675)) (node (lf 105015777091735) (lf 1080973869248479299) (lf 891813891356016662) (lf 105015777091735)) (node (lf 66526963769431) (lf 7896071249239915102252) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175194349) (lf 9150593984532266614870) (lf 16175194349) (lf 16175194349))) (node (node (lf 156136825651220) (lf 3178861) (lf 1098987168514752520) (lf 156136825651220)) (node (lf 12953559221) (lf 6420223629252828135454) (lf 8781695104366632828964) (lf 12953559221)) (node (lf 17114587351) (lf 9371846805035894243374) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 138001863180302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1384489) (lf 1008895937332641822) (lf 17180524556) (lf 1384489)) (node (lf 1026930679425286276) (lf 9150485867354883948574) (lf 1071984267011932264) (lf 1026930679425286276)) (node (lf 7047274535) (lf 9150666023434607001652) (lf 7047274535) (lf 7047274535)) (node (lf 14020088513050675347516) (lf 891803996086911014) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1433769) (lf 1080959579020197934) (lf 1071984262045827086) (lf 1433769)) (node (lf 1062970472097464516) (lf 8855301938875533361192) (lf 9076870059731589120088) (lf 1062970472097464516)) (node (lf 62129722662957) (lf 9371954901322555981888) (lf 62129722662957) (lf 62129722662957)) (node (lf 3449251) (lf 140750777180230) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacaac9c8db10a9564625d83feab1f147497a558d8b2a1ea4a9f85410cc1562eaba8068ab13153c2dc55878b725616a8688f4ab071e1cac0c62d2aff1504369447986b215741b7447788ee12e423c54a380be528aabec69d0ae2152aabdc361288955e61358054aaef0e7c1e585b90aa64b5aabac02d00524542ab9c58708aa0e3214bc8db10210a5614a82d3052d55c62b287570bb555be027806b001101560908054aadb198c33487c10f65208648d8820aad7119c1cd5569801e002c06a55678016035a02ac57f00aa059aab2c69d0e821c92131c3630729097e13182cb04bd523602f948caac711941ca4d4998d2352417d8c5c98d30bc417582ed18d1037625a84af06561eca06cc0dd002e036236ec70929991b5e04a80a68c6b1b7429986d68c6318d42988630aac30b4416487bd0f69557e26d8408aabb24d442ec90d10b9556e2be85b8aab306940f455578aea0552aaac5710da9554e193828eaaa3025406b554f8a5e14c4330554da6ce4dac3369368aa974f449e6866d279d552644188fcaa8f15b4a3c413d823e00cc0e0813c8e4f1ddc3ba87e08e471c8c29d872682fb16740be554586c2136c1c04881928e0b1c4488880aa8709c4aa0c94110eb249443a553f8b2a1ea4390553d8e421c7c1468472aa770a14239491192562442a9cc12b035e0092a9bced10e5e3b02a9ac0190a9507d60fa87ad0cc154ce4058068aa630d6c02c838caa5f212448ac905122954b611082e6aa5700fc0545529825216642a55527911e2022a92c09b08c21112a91c069108b2114a90c92b1015547e44788f4917f236c45f551d80d2227c4948808aa370f141d58ebaa8831dc4a2046a38a961de435184ca909f0d6c090884f113e059c375838caa33047c01985550281545e2c685d6aa2b0b1c442893d10f124be08f948302811ff649787fd11be142aa89c30f0675248e177833a8fff1ffc491551186b20db2a87c8432a1b24a444f550b896e13242005509823e04f23bfc7710efd1a7e3bc869eaa0f0d642a983b706d9211e40c8846aa0b072c173469f8d3e132aa81c553077616e2a80c095015153fe28183310f6953f6a78850aa9f71ddc27f871b0f6553e618b80bb021153de18d80870215530e18794c2a9eb0bec3058782a9e71434a78c33d29df2394473888c8f2f1ddc19284fb0f961ecc2ca830109ba1e5c2f394e0a9d713eca7554ed89aa1804a2054eb8eee1f2ca74c3250f69539e466883aa9cb137c3cb54e3886218fc9f454e18eea1e543cb869d0ad6152a055c0ab001e02c2a6fc03f06f51fbe00487ef0fd90e7602e839ca9bb1ddc37f87b309721aa2a6dc50d0f4a5366a1988dc904f2494413439d86c611bc2cd839ca9af0cbc3db54d58ace0de2a69c1290502065c0bd54d18aaa04f2a67c12903260a040bd54cd86561ec2a65c59302f553260948593032a05e2a63c6fd0a4616e2a62c2210521530e178833ca98300fc056536fa6ca4d9c398936ea97f025406d47b78eee1edaa5ec361024e010401254bb8ada0ff41c047f78fee245aa5cc46b099552de7888f0f099552d6a4288f6a96715d4020837ca963236c44d548592562112426c22d055d1fee2c894aa83e31fec426406f81ee01ba0f6c1f103da0b9a41bd485106d0e5e1b18396a9570d8c1cc54a386c652aa350c2430ae61a8436d5443a94620da211c4231003200441e48b7a88622daa57c5e70cbd52b63bb817d0b3216743db54ab8b3e0e62a54c59d02f5529e094817ca94b025406a48b39166528e49e88dca943150436a549f86c60e72a4ed4870a19526e1b1859f07395266094859f02f9206648d8818a92f24f4459490192362402a4ac4db0801524e26e830529231dd43cb548f92562252a46c59f02f5522e480891b112d232649e88c8a91320b446f4801900222da42dc93110b5521ea1f88dea90b24f449648cf91ce233a466c7ff119921de46788e710ed520e44d88db1095520626f8406a8ff174c1ee54318a5a50c444947b18eee1ec2a3ec895125623daa3dc6b505ee1e02a3cc5e70c5951de48386768bbf14bc39045dd8bba14bc2ef54758a76150432f54738a5e14c432f5471900624da49dc5950e41241e49d893d120d242e400890aa8a30be4a28546fa86624b2a36c77309e618fc3cf546385ea518aa35c29905b607daa34c12b025a0b9aa17c7730c7e50baa33c775060e18a43cc54658b5a19e2a23c771288d518e3b884d90d6a1e02a30c887105b24c4416545fa8920ce2a2ec88710db24c4436545b86ca0d9c2655459828e075aa2bc3630b2e515602e8398a8a7180c0e3545189b2180c3c1544f844206b60d6830305cd513626c80fea8971dc435a83390efe5126a1f8886900f201c464845aa88f13643c054458ae20dfa475c843111f24a4427466790660cfa332c6650a72199a402c805111d219e40288668fd71fac475852ca88724344a14863921a218a42fc93d10bd510633b8783121250fe498892ea8731dcca1c543d910a50ee49e8836a87313d431f831f0f4a50de0859435928a20fe473883ea86724f449d5431925223aaa17c31309e61e94a16c33d106724ec49e88849007200c419542b88620d06273850c867f0d0415b833ea853134c17780fea84f13ac1888108a84b190c33c542387c20ffa288c4310852394a287c5110942143aa10c30d067d) (ReplayFast.packedGroup 6 0x2154ae682652b29573e12882b0ab670d841e885dd0db25354369868d060a539248cc399259605fc2a685211eba163c48c85d70bb64bb434686830aae156497892d70d3a0f441e692e925ba578cab2872109fe53a415954d3873205fc2a685930bae176c96594d324e656ccae5d2d70ab2573c97655b387a257721ccd5db073156be1fd84ca922f1bfc2a5484f809a56921ccc3992bae213a44dc195122d213e1cc85270a424b74026889b0b2616342c792bf25de4bccad795b700d2204440488db1252215442781650c864b2c0cf86891879226e1cc854d2596067c48b45258cfa57521ccd2ed0ab24b5c1b085250b220e62292d2ed0ab24b5c29092dd009a14942c9858f257e4bccad795b707a201a44048929109e386a292c04d25da156496b855725e21494290889b25d2562c4098883114e5694979869d0a4a148440988111106236c4538855071a56cc223844d2b964afa44dc04d2b6e0f4403488131106229c1c6844709351926975889b0c9157461e685d89137576c44d856302fe577c2c895d0abbf226c48c92f302fe4b7402685872b5214e42c9858d257e4bbc96595df2bdb4ba4ad288a511b62154aca812104ca5732aefc17f2596565434485dd07a24b5cadb812125e6161c026835b0ac63d747ad82652bbe0764193816910a2215c4958883112a229c1b6957307d249cc317827b03a65412aefd5df25e957ae49588ed0a5957a646d891eabbf3d747ad8351042a0ad40e981cb04420b9c195851d0fc956d63c386d2ab53158c0bf95d09233158c0bf858f122f1a242eb489f825205ea44dd5db113d1fde3fb889a920724a448c489f913e1644976817f12064ba4ad892d7005e56d497995a9257e012c96595e92bbe175c2b292f10e5e1a4c23c889b11b6245c35f822d056157a6979858902420d6497482652bbe175c298856525e21cbc34984791136236c4788855123e14b40b486fb0bc607643cd866125dd56a644f89032b5156d60bf92e92596039493982852b2956c62c883cd0ace176a481d5b1113f576c96e804d06b64bb40bf92cb2b6a4afc090858b113e16342c792ef25e6178c032959512064ba4ad280e71142488c495834f11da0ad429682510d264bc2481c90325d957360b481e12365240e2c695df2bd24b5c977826525ea178c2c5812106b60d44ae6889b11b6240c42a816922a2076432183f3042a06ec30655e987a2579eaef85dcabcb094436c489f82fe4bb4ada92bf0b16227c97495952bc7013413280e501ce49cc9118285069e4bcc15a95a50896094445292f111b61cbc349891f0df9227eaca92ed2b6e56d495f858b024201341ad8265113e4bccaf085310ace159496b92f10d26579444d88db11e2215429681690bc6578aaf2c35b2b9a4bb2af1d2ef03b21a0c331489fab6e162c090804d06b60a1493991512bc2159c96b83f306da224c49487e9113e0e3405b956f236557862eb95df8d1a4bd2adac04d06b604a42c994d302f649cc14192f32ae6228449588952b6a577607292e8ab6b0d6cadb80e12446573496b95ab8ace56d2324d2eb2b561924aeb95dbab924b2aaebd2cb0d1216442b195d6aba70f342ea55a1850605ea324d5ab25d6574c95f86492b7a5684ad755d58bce198a324d2dd2aea162c090804d06b601a44058813102224ac44188db11da229c42a838d2b7605940ec95d525e61bc429685e10c924bbcaecc67d0b1a198aaeac58b024205940ec835b2ba9574e97585932ba64b2c3b094d32b4e4ba2ae9d2eb0b2656ac2b195d3259556d61b095b4abaf067c2eb55d58b1e56cc2a086910a5a1924977867d0cc5574e0cb95d18bae573e34392f4ab971c941469272ab574bac97695ab2b964afc025958b101624ac44a87fb079a4b5c1ac802f2b9b0db41f99150ab9756c4ad4d2e90b2256a496555c98eba4bd2ae3c82d107157160da82e687330f341cc5521aa422252ae1c02f08f156c62c88363079e0e62ad5d2ed25d64b74ad595b0ab834bbcadfc41d236556d601f95b4ab7704842c58166ab73164ca6955ab809a56dc03488131106229c1ad95ab257e56e497995732b7649caadec75b25e956ee2c994d3259556e6ad592bf2b720a0c96555b98b2604a40ca817aab570134adb80691022236c42a88131106229c1ad81210b1656ac979957302ce49cc13292f30b1604841ad8f5d1016204c408892b1106236c47688a710aa0e340b38165088e1bc40ec80d90a5a17842f192ef0b1a198c33486810662140c3d955ab8b16048402687492b722044ad588db04ca21540b355b980d256de013802f25ae0d842b395b587a20dfaad8d5b125d256bcad392cb0e560a140cf9594ab57163c2c5812106b6202c40988112b5624ac44188db0d0623b4453885525de56cc2f186910a5956ce1ad81210b16059c1c68265088e1c92ad8d2e92596569cad7874b0b1e0a14ad855ab8b1604841ad880b10262044495888311b623b44538855071a059422381d92b561c92ad8c19f18220f542b385d704260acaad7d2dd25d2013497995a52b5b227c49488092b1556ae2a086910cc614b42f192eeab53534cad3c0e524e556961ad858708960e32a64c1f32991568e0f98178ab431d0c97a559f8d261bf224ec51d09395676005801b2889563eac78498ab37039c9115599a91e2282acbc00b002e09440565595869e)) (q (ReplayFast.packedGroup 6 0x4b5c1b0803f06fd23f6073922307321cac39892f32b924b5c2a9802f06dd215601f83991eba3d6c2dc95890a9a4bb41c094bb2b5d01161b692e9216e0e64965885528aa0114979857b298e0254a9f805d0bee52fc95f82650242012c0b38857110623f4a60553fa98e0e6402292f30af6515442a92cb06da4ba485b85a325ba0f6c02695a50896229453c8e231816236c15188fb297e540c2dc800b25ae15341bf54c7a16e0db4acd92e88bef064caff4045a8aa215496590b7050a523491194bf008a017402d92dd257e17dcac5548d86da4ba407390b6a8ab23b49394921a8c20cda476c36d25d2039485b4855a5960db497490b707321cac398873325e64bc497a869d01ca49cc14295652a7e166c97795bf25b91bee1ad960481371a7c265809b088917de09083990afa204c408888311b623f442a95890b760594976866b03b224821b6d0b707321bec2fb844708ca119c979927300924b2c1b694452c1e23b2a22c26504d64afc0c995ec86db0e6485b85f70df61194979846724e64b2c7ae8f5b0e561cb497a92f1288a4afcabc88511256225407092230a3a094424f863507961e1c96b92ed22a255d41ac855307e60db2a22c3510252017c2cf8193291a05e413c81ed04960ad2476c57b298d17de37d90b7259617dc025960103264afa2fbd2cb0df642dc1cc95f924e617dcac788ed25e615ecaca805d073252fc1328281257e04840b38857110623f4b0948ed8bee1becafc927300ba4b2c85b8285297e56522fbc6fb2bf249cc02e92cb06c642dc1cc880b10262044ac1892b1106236c95f88ed112a23f442a81210afe059c13294bf01b6488c007802b2c2e4bcc2fb85b92aee15342a9837f25ad17de1b183990dc61cb497a92f10bee4b5c1e594448bef0e641ac855306da14b42db83e90bc219ac2fb92ed0ad65152b0bc3990b3657d4ab283cb25e24b5c2a8961186b20dbaafcd2cb0df60e64afc92bf0afe5844979957910ae220c47e958f2c2716e4abb855125e258363ac849aabf342dc96586fb1eba3d6c094805f0b3e064ca46817901c209e40f695b5a446092405555839026220c47e92cb0df60d8c1cc8f5d1eb604a402f859f03260e6ca46817907960a0c13c81f303da4b5c97992ef0aa615ec2db95770cd619b4395872d25da4bd4978856b03a6560aad6c12102cd1bee85b839925ba0d6c2be804d2b5a1beaacad59524451bee96e960d0df64afc090958f25ba4b2cb0992732c224bcc85b804d073215f47ae88131022220c46d88fd10aa57e4aad95890b76059c0b292f10a9a4bb4335826503b2190c3ac849901b24bbc27e86652baa0cc429d95b50f651beeac792dd2596584c939961125e642dc026819300b61beaac7c72b2b1d58560c982810565584eb0892f325ba4b2c85b804d06b60e64ab988a511b623ecafc92f10eb2563ab08d2cb0e9a563ab06d0b7009a562a490c64325de1654aea46fbac1e04a41cc857d11fa2484b05955b0b7605e40ba85230b320994b0686faab5b111cad6838cac1f220c409958aac1b18fc977417d80b604a4146817cac1707ccae054c791fa2484a635609abfe569ab03c5510e66556aa60d5030b724b5c2a892f104a25302affc1292bfd5816226838cac03012cb008129257d580e1cc872d25e24bd41288353056958060258049257e49ccaffc281291957e62a8872d2ab5572634e85712bc956862ce95a0ab53179c3d4865eab2b00ac034554991f6236c4088068a937017ca4d54558f0e18aa975c8132a9216da1ccd5a907320e7c975859106c6515485b92cb25d65724aca556b80ba55aaa2ad45524e557d61b1805d08de0e6aa6dc4e929b556f634185d8ab534b741cc95a92b2a56f497555cd8aba1afaacad59525952076494881cab2b4bac1cc839f2b2956de91180e124e556a697483b1216d21e649e8879058d0e6697583992b52017493990b7259656dcae4c7612bb956de96590b700ba49ccaee83cf2b29149e2c88526ab534bac96595c925d60e6496e95f5257e162c85b92cb008a57e48d9819f2b6e4ba4ad480e7114a488c46d834f123e0ad415995cd04a2099497992f108961a4c39786fcabfb14e42eb55b7a5d642dcadb8399259657d495f92dd2bf2067c8d9804500160d3c15a82b304420994a80858b02420d6cafe816910a224ac44a841d25de163434185d70a9a159c1b792d6abfb07640f092ef0b1a1a0c2eb82150aca57ee1818260ab534ba496e95a5083a4bcc977858f0d0656a2afcd5f500c157de34e871eabeb42dc02d92730016005c07095f38152488aaf8c41d25dd57be2a0866287330e6485b55ed82525232a65c129299557a63fb86beabcf1c3c23b55e386c20dfaaf0c5310cc5577e2c785d6abb7130425d8470abaf2294af486fcaba7092415a55cd850a0acaae5c249047a0b9aad9c5e30c1950c62f19430ab53175c2ee856707a956560cf95e6aad716441b183cf2ad5564e29e853f0049534e13d82e692330d6c13595732b761926ac988a48a4f159cae94399a5d61924aed839902fe153429385912b62572c2eb452792324bcc1cc94d3257e4b2c025817f0a424b7429395a90a76163497795ed02fe4b2c29386890bba15341e892d70aba4bc4ada92f48a4f4bcc025854d0a4e14847ae92ed0aae156497892d72bc214ec2c692ef2b664ba4ad288a511b6) (q (ReplayFast.packedGroup 6 0x237aab7c22104b1558e2ce8178aac31b3c1c055578a0a046aa9fc58d0ac619f42eb553d8ac6175aa92c3ed2a0d53fe3419516a9f70cac1735475a8ea1ca2a7bc4dd0f2153d63a982b4a9db20b4a1454678a9e19cc2d948bf8b2e527a2ddc8bf0b752de601a946696b32d645bc80bb1b2d2d6606080bd16b153ae060838ca9d30b2414c437d8ace0df2a72c75b2981537e2c7874b0bb5535634085d4a9a3163c39e95f6a99f56641c645bd917a225a2ddc5bd0a4216eaa63c8f50b65530634685dca97f140c08954bb87c601baa59cf571eb2132aa35c32728d54b661f79510a5ab4b6497083b725a952b6a4c8553007252a647b948f2c2122fe45f88faa933154c2db548d8b2e0e6a324c649288951ee2b185d4a8cf0fbca8354538eda1a743b552d987560e8496c5451881e24f620691ba926307cc495c59902f124a63a186a8924b167c1cd491d8b220e6a04dd45b0135246e2ce953c82f7064c0bd49198ee253b2486c1292959241617d945291e70ebcb03489b8ac6226a478c3612af923be3ac95e491cf016448c48e586b655ca0fac68503e9236e08f94d091b31dc4a7a47978f2e53aa3c2c7710f0904ee08f813a8283047c0a04139823e04e209fc11f027d0dae1ac836a86e30d641b84169824205a20b1c12102c50e361ad838c82cb04840b247a18ee61e823d3c7730f4d1e8e3b987a28f3f1dcc3cf48d78ee25142448c77128f51e063b887808f071dc43c147a58ee61e92420c891108120d644888349187239c46148af91ce2392441c8e7115d1fe644187f89027220c409487d91b621f23fac8db0fe9229646d88a49037236c40d48ad921a22b2454c90d11512166486885890df249443748c192622302434c93110d122ae49888aa918b24f44624871927a21c243dc90510f51fce48287f291ab241448e48bd923622f240bc92b102d21fe494887e8fd324a43f4452d91e614b2469c8f10a59231e477852c895b236425648c591a612b2461c8d70959230646a84ac887b231c21e487f918210f243ec8c5087921ee461843c858f21f4163486b90fe0b1a434c87b058d087e435821e8fe721a410f40098fe600223f8c7f100111fa63f480088feb1fd400447f98ff20022a2ac7870ad65602a27c5410c59511e2cb8262a88b0164add484f8762213a97ac1272aad04f62ad813ca5e70d9ca9252f189f65582977c77529c94bb627a94f6a5d30d84a6f52dd8eee53a296bc36129a9027607a809c8d531de435441b9825606e23d7c7770f5d1ece3bb87b28f6b1ddc3da4179825205e20bbc12902ed0f9e1b283e682ab049c0aa4153824e054a0a7c127029d0546093815082eb04a40ba437b86c20dea1c0c361070117c63bd85f08f2b1dd43ca47938eea1e4a3c8c7750f210e6e1b1839a845704b4115444586ce11120a6c1270299044e07981128f331dd43cc52cb85fa511a1bec36106f90de61b0837880cb016c03252bf8b3657d2939c05b2b71488e19594faa3671ddca7f515180be526285bc36129653d7626f94669eb7014c02c91aa923f0b6c16a829091fb009429e8178872b0eec1ca41678afe0484146816691f319b42d948ed8e5a567a44ac5972955215e2f3862a90ab0c9ca2748539106215a408c3e308091fb613c82e6893b547c2db439989fe535a1cac0392a0651f41b7428daa3e16e2032c129051a52a2022d0b7008a05fc9658065009a580496e4065a16e0e6402292cb1eb63d740bf8185257e019402f859f02f657fc93980e12b6901961cc90b7008a061495f92cb25ba019497480e50fd9019685b8399008a4b2c1ca922325ba15f41ad83b300ca111c1c688a511b6247c0c292bf02fe0d3c24e92f31022214cacb92f10d261bf413292f50ebe0aca429c395244642dc1cc8045030a4afc96e857d06b60ecc0328447071a229446d891f2366214c0f995f090a742dc1cc8045259605fc0c292bf069e12749798811025205e40ba853b0a5e099437e869325ea4bc43af95e490230114965817f0e56580a1cad0b707324b740228185257e4b2c1ca87eda4e6016c40894ce80cb0e6485b92dd008a061495f8129259605fc032828100b6582c0ba406580ca002c00b9273072a57ca24ec2830e9a0aca058c129050616740bb4065a4e642dcaee8399216e01140c292bf1eb63d740bf92cb072a488c96e835b07660dfc9799573114224ac03285a308aa1fb424e83d7007e02c40bd88118b3257020bdc12902f605e413c81ec81630924058449d94ea125c08b91b322a22de405a956e872b038485b437f82525682022d0b7073201141df92d706c20f1c97483b325ba0e7c965849d007e0dfc2a685370a5e15b42b892ed25e20e54223846508ce4bcc939857b288a1cb434986fd123a241442988f900aa16d495f866d0326017cad192ee893b4b2c85b8399008a0f1c97483b325ba0e7c408846725ea1d7c24e4811ab6e42da236c59b2ac50db602f94aa808b42dc47e92bf00960e6447e92bf0afe22541b1804506da4ba485b9455291a488c476927308d611b4a5d92d710222152a5dc3992a06204647d88db1022562aa2ac3990e624bcc23795a691fb2254965836d25d242dc0c9960886df0d642a9836e912b4b2c022844706da4ba485b83990b464b741ed835b0afa01341c688a1114a24ac46d889511f6581c07392f1244623f4aad95030a9a) (ReplayFast.packedGroup 6 0x506a024c521224a0d249d7802f0ff6480c0238069101652149c281df02f64d0c2bf940b2c3a4c14a8481bb0aee2024447804904ca058c0ec8683033e08541b682a10bad21de2a086d88ff70d249d795f122490d261a4918c88c7077c0bd9343224a06040c29305270a585ca0543498ff6502c0ef803f069255eca0d855102f64d0c8928185240600a402395e30aea4c1443b880b08c601a243bd12500525214ac1813e8693480c43b93f907960d2243bc39f10ee4e1295ac53b2bdd21de0bd9343224a480c02387fb281615fc0c295c11012223cad68265052e23ec0ef8877069e16e43958733055e0944a0d47fba4060d240ef83cd2b564fe489287fb00ba039495a41df83be4e129e4c02b077a5842934c8850679077e934912503be57da426c84d027d077e89280e103bd21de2a685550aa24c14a0d80412c55106e2ba962883bf480cadd940b224a00ac023817b26860614b0f80691012223c20481210afe11f4ad681df08364f240248597256a0174233949e883700ac023806910125434405835b071a106c04087ef011a0244047827110ee116aaddd1252ba64f240bd93432b764c140c0802b2406011c0cf95e500d2577402486831016523c9018349224a00acb11854d0ace5882b11c0490b1a545c2ec8757079a506c23c93aeab7701242b4819d0d0656eab10d611275d587601e9616ab7756eca8b55bf807a15cc12b8152ab6f0f2caf154178aea01041c053e5910e0cea820c57d076600b41b7c55525d505ee0248599224a410481f81f302f605fc0bc8177002a002c1b786832816061c9c2930504fa09e4adf82e7039217bc0dc436f809207cc2cc95e1009207cc2cc817f02f2002c0bb9125208240fc1b7940b030e4e14982827d04f256da1b7c17f0092545cadd938482f701240f98599224a05eca0594c9032a1a0c02d92b506da545c9c287612c390db602486832bc105ee0248599240644940bd836f073e0ecc1b693c886df4494ae0918c82f701240f98599240605ec982818f02f2017c1a4d3c9081e4f920bdc17b27090d0e2a085310db105ee4059485224a00b446d81bb0aaa0a5c47d804903e61664820903f032605e40bb805f04fa09e49e483b30afa16dc3358663042a17bc1a482e68093505c0bd83432816588402493052c4615542bc836f0b6d588eb10918d02f6449447d82972b82480ab01c2972c495706014804700d102b604a824d01590dbe33893e480934494a0b817b00924d0c0259621231a569c9014049ac06012495a9041207e016c0c7836f275e0104ae09384ac074494b019621224a4634014817b00d10126b109125231a00a40bd804900d24e14b1393050686502c405948f231a4f945bc93af00824494a0b817b2c420124b11855128361534b15436f9016523cb109125231a00a41a1836f281558ae0cc824f02a558a602095e2ac4f44940249621231a505c1a1940b02f61554b1193e4ac4b00a40345623805215e433892eba5d601a2b10c3432816587e8928463878a4f9222fc46308be132ab0ec0e527f1586e0f08408ac3300fcabd5617833a15a4b04c24d02a558162b2874f0ba90d0e1a1819f270957e602e87faabeb1584a8855a78b0a00a4afc4343a82e4f94b0c938502f60d0cad395bb2b61569e9f2918d224a4ebc20183b92b4d0d0e1a1930527ca0e7c892918d005258140bd941700d2202ca4795c92c364ebaae4c56125b10d0ea0b95c906864f92a0ec64302c90d0eafa93af068658242b49125231a00a4b02817b07de01a4405820d291e175ca88855d283a1d3ca0d55f5ac1215a4a0b95f527ca585cb0dc3cd2c3310349e45617841a1762afad4172b931644ae44343873e57d41a193f8ac270f842f8560f8b221762b05c221052558262b4815100824ebc0a79125231a00a4b02817b270a5774127941b0aba5844b03c89d102601a2b02d1252c07011c90155718b220f34ab856018b0a012cafcc1e100d257cea93816486875394a0e417ba82e0d0caf9940b001605fc892817b26860604982803d24d2574cae455f781ce4fe2ae9d12501c2039c95a956b27f105ee2c99125208240fcafb92b501c203949c2926927f205ec1a787612ba557de9399384abe744940c39305007a49a4ae49125270a06149a1817f2bfe038495a43438686505aaeed1252bea4fe43b095f32bba4f22afad12507864f92af9d1252b624ebcaf8c3b927c9579689295dd875a4f921a1d12502fe410481f95dd28160d0c982818126864e142c9927324064ad407080e524d24fe41a78761056a09240bd805f083a4f221a1c17f0ad2054c0a88303270a0724af292b5224a410481f824d047649a417380e7068609fc9fc87610565579689280e1270a093493455dda24a05fc820903f030a061c9a19385260a570402f95c9a792107490155c1ab7e05ec297815302a208ec0e481ed05ce09f40ba55bf839e091c0a655bb8eba5072adcc59f02f156de0a98151048e56d60e482e6ab5f1fa440a807aab4f0fbc60355a38ae6054aad0c221064e0a4aacfc4af08e9566e29794aaab3315a40a854d58b1a5352acbc89f02f2054c42a8150ab2b15d40a9558f8aea0542ac5c13f260910262bf818502c9100e20184b3081156261948292ab0708b405546fb80ae1beaac0c6c50a9555f6081811aaaef1a4c23c86fd11aa2262ab9c50b1182)))) (q (q (ReplayFast.packedGroup 6 0x9ac7d98049204240ac5bc8fd5282e3d94b8a85550cd616e4821872b2b1940862cb8683033e1d2c1b685d71faa153496c481d9f1e00a4023881d204257044058809291e103c7f9903f111e56b41329710a07f14842bf8589205640fc95f83cd25b23f52810c3ad078a0f0c7f9902b2ad64082b88c0f501e6103c7f9805d01a920767c7852982fe5c440c08fb31eca15a420a90390d06545c3ae90428187048440e888f02ca058c044852901861fa2b8ac181078a15fc1b7571389ee042ab88cf8f030a40aa2dec5bd2a215c3e2a781850b6d5c362d9947d16f15c2e0c180449e8b3d140729022ae13136417e8782ae0f4bb4b82d43d06755c0e7808415081e3fdaa5bc68b1e2e19fc34594b6ab73017cadc54b7a96e405ab80c4bf098a017c2cf85f7293e52ac1e5837f08e952de20a904e9e0b3da40c3902e9e03132425f84b7098a3c14a5b840d1e01592e27b964b286a53e2b7fc01900361634b6856fd81c63a92b7dc5972ba95bae2f3859905ae0b742b196eb2a7e54a43818292adf3158c2ec55d98bce5762b7bc7b90f295bd679380e11e755bce4228138ade33f647db84792d9e411ab77d2731e895bb636286a8add704a40cb96d18ac60b7426285e72a7e152c3ab874b0d515286a50862c908f211c03d4191859e0b742c981910bae4494b68889f0d9a00f414f825c82ab00f40aa484f809a547442756e98e863b62820c04d20815b9e3d9865e8daf00fc36b56e5850a0352b71c04d07195b861b0836307b15b7e07a80a8adbb15ec39885b8adb703d4079846701ad5b6628e83530235564e07a80f72b2524be4979510adaf0fcc1df9510ac0f581ca884f6d9eea1d3c7b656d59d6a010475456d3850255a2b54c4eb2d515b4607a80f72da117462e883d6ada30544093853500493ba6188833a9dcb3ba41f883ed1dc93ba677483f31f955b3e127814ead9b01e408046138c2618742a556b78852133c03c810126865adab65c4d12c915b26186826d2d8f0cecb62c87511115b0e3bd85ed09955b0626995eead7f0dd41ee56bd8192033c01256bb89d21dcc26988c082ab095c0aa56b986c20d941ff56b7899e0fe2b5ac61b0c22152ab59c6c90da2152aa0dc4e92836536428556b189ca13a46fb56af8a7614bc36c56ad87ba0f542c8949ea8370c64a0d56ab898212ec23a56a982165a9ea21850a86470c8c19887e4ad4b4e6488283a727695a8e1dc83b722415a869d090f3078a4eaa97ec299052605ac15a52c385da597a85ed0bd25fa061496141558ae60552b4fc32f2d3b1c1cb4dc4ff0f655a6630f83fead2f1cc49ba56958f8e5a3e32c968ea8ef10aca3b5693900a12b2b48c4fb0f865a3e19787b49267021c32781e8846b1ad417d86030efe24cc49a886f10ba08d2b46c3392d1720cc3d1566f89ba59bab44c85f03c55a1e2ce8176ad0b1344448568386025242b40c4b108e959fe2d69410acfb06940ac81e4acf7069404381e8acf31904b3bc31f09ee1e92b3ac56f02a159ce26c86032cc21e0ab38c087270b07a49c28424ac57027cb1548778ad621dc317566f8fae5242b36c4d50f0522063b986e9043222043d1566b8502016ca52566990ca07a2b33c56f029d599638487b290cb20fc432566382b2078a11ac131038a0b1411a5661834a24b449a885f10ba242c0f281c5030619d2a0dc4e92835597e0d281c691b3135446c43f987be0fe2b2ec7cf2aa71b343ca5477862618fc279947682df05bcaa9565b8fea234ab18c4ef2c61596618987a2ac6713ccb1948cf919e116ab2bc641123158e626e830709f61ef419594910f661ed430b9638ac430c1cb10565589ea0c7cb1956538c821e92b28c4bb0809593e2b695e2ac9b517c3c0564b89ee560ab24c3392c8f51243c156458c7e51dab21c4c10809590626e87949107220c1fa5541aa821e8ab1fc3df07e9588626e9620ac7b16640bb563b88565092b1cc59529c158dea1987a4ac6b0a0c23a4927900a249ab10c7d32c4158ce31f87a4ac631b9c3d1562f89ea021c086562d8286096ab15c6ab04b909be0ac826eac530f7c2125627813e097ab11c64128ed58863109490ac3f0174a525477a8ee1e92b0bc801084951d62ca9474aabb55740e255f78b36098a45bc8b7084157c632787a4abdf029407f55e589520fe2aeec4f32b05574e4618944aba30e1422e55bb8dee1e8aac5c0c104e1560e18c941b8dd21e8aa05d47327f316342ec53af8b2605da9c2c86711714d0e4568830919f233c4a24883910624da982c573029d480e01e814ca31b02cc36f8292a24b15a40a7486b829e0534297800b02f11fee0438bd888c701741cb436d8ace57421a4c58b02c90ac62bf804b081256b410c831503bf07a4431886a82f713ec3d94049a24a05ec9a181df00920604231803d260901269c287fb224a480c0238349275e00bc034829711f62024447817b26860124ad682650562502c2a985b90e560db41a782ae86db4e143fd91252406011c1a493af005e01a4405948503be08b4126958a856305ec9a191252406011c3fd8349275e00bc0348809111e0124ad68265270a202ca42948f03be58741b6819f260a0ac42b0822d027d01269c287fb224a480c0238349275e00bc034880b290a523c0ef817b268614842bf940b2c3a4c1409f822d00920db40cf82b086db4494017875708f2) (ReplayFast.packedGroup 6 0x158c477817f1ed2408c8258f6503a23c747db8027029e3f64b67822d077a411cb7886930e5e3fba0c8c19102fe05dc477902306fe0394b778fb682ef164c49881f30036016cb758176832305fc2f08f651e3a002ca8581908bc3158c0bf868906fe1784032902b11de1bf22f0c5e10ac605fc34485930bae40e426484bf096e131446a8ef7144e1074a594a279ee21604395839f0b260d8c02f83cd293e3c347aa8447004e55dc7b648d5897e17842b1817f0d12164c2eb872b20720e7c1bf88ef098a03cc01688d506c6017c1e6949f1e1a111c23a96d31f7e3e7c2c095771f761d3c7e148d591de03d425f84c501e611c446a805b01ad23562b1817f0d12164c2eb88ef06fe12fc25b80f30dfa1d741a7851f02351bf637e8f348bc305fc132859302ee07cc44f805b06fe1a242b188ef1e8a164c0bf82652bda17842eb46fd81ca3eaa2f0c5e1083a3bec3ae8f168bc33e8c3ae8ffe86ff1a242b1817f06fe164c2eb8f1f0ac605fc344837f0b26175c3959039073e23bc76084bf098a1784753805b00ca532444f8ed51d9a09942c086fd088e11c41b183cd1e1a3ad401388a3aaee3b443a78ed88dfb3a842c9949f1d72112ca648ecd0b021cac75c80532b4a228c46a8ed90dfa1d3c3498ed08bc305fc1bf85931d421784af681771d7207cc20e8ecc8bc305fc05985630d120dfc2c985d705ae0b74b74829286ff23bc76085e11d4e5bf42f08ea71d5a23bc76086890ac605fc25f82d705ba13147908f05205611d414c8ed50b1209ac2278dbb06fe289cb7f8ecd0f6e18fc6df437f82fe1a242b1902b1daa23bc013803f1d6a0dfc7958dbd2b9e54da2f0cead02fe17847848f051e4300f47b24f0991de1a242b1817f01ea12fc26280f32056587476a8ea90b123c241328f211d6a5b7c1bf803b0016035c22384710b22175c795c72b0eae55dc7684f2181ea54aa784c4bf098a03cca5280d900ba11c22f0c8ef0d12158c0bf82cf05ba3a942f08f1d1e0a3aa48158ed51e120984a9b8ed1046235ac78fc75d1db13c260bf87572ae254fc7844f1d80823d922f0c6891d6a1784758856302fe1d5c2eb853b0da61e1c76c45e186fe23bc752803906b23ab409086890ac605fc768855d08f2224c44c89151e3640ac76a85892a6e1a4cae686b90fd608c43be85e11ef23aa278dc17f059e0b74782825d03a244921bfc8ef1d8205fc1cf83a320163ae206fc05511de05fc07a80f31e423c74097856f1eca074401e96cf0016009c0a7822d01be0dfcb6a8ec51d823a947688553077658443998899122a038cae68ea70d265b9476a437f86fe3c6c0738f2c9e3706140738f1e86ff40740c28f8681bf015478e856f02fe07440a7822d1e425b3c4778f65008200f400580df06fe3d7c7958f3f1e723c6c79e8f491e8e1cc42a993c90d2657a2795c0e501c23caa7afcec11d4a038c7534f1d82fe3d3478e8ea11ebe24c476684151d793d7e7a68f1d00be3d4675c8ea1081e3af2799c67f1f5d3c760bf88ef1e423d3406f8f8b1e3a039480e40df81ea12fc26280f300b6019414095ff08e2037a78ec8ef1e42061c7af8f4d01ce3c747af80f32dbe5b4c0728f329e433c847b08eb09e4323bc0bf8f65007a3ac479080e71f5523be0bf84c9059e12dc16e88ef1ea215bc7b281d1007a01040a7840104ba3f547c98f9a9fab1a2481087552bf93e6e8218eb09f273d440bf8f65001623bc4988fb71f4e105477d4f839d7a3a8420a8ecc832307442b78689032218c27a8c8ef1d6205fc4778f051ec2158c34485930bae1d6c7e14f059ea23ac2477d4b702fe23bc0058f651e0a158c3b085d70b263b247ab8ed89e0b05fc477800b1eca3d3402f8faf1d923c127b4cf9303023da27bac04503023e0a7abcf7503023e6a477c17f01ea0b3c25b80f71faa23bc0e894bd2d9e542ca5b86311d921e52477cfd502fe0b3c25b8f570d121d842ee85d707a214ec29c95932a1618ac0218ec911de1e527abc17f1e9a24c47ab8ec91e9a05fcadc8f049eaf3b247a6817f126240fcb808f049e135c0c75e4f059db23c147ab841d1e1140fe10281fd1faa132425b903f1f661004317503f840a07f47ea82cf096e542c31786310a821e5447780429fab05fc29785310ada158c2b7950b1e9a05e41028ec903fa3f527a6cf4d207e3b1296cc71b05313fbe3fb95cc9e133c240c38ef69f5f16640f995d49f173cfc0c38f329eaf3fbc0c38f569ef307443164f519ef206047a84f619f5e061c7a84f4d9e9a3e2c0c08f609e9b06140c38f4ca0873ebc0c28f78a07f3ab40c18ea8a0731a242c996f8944f03d407b8a25144e0092815c74b2bbd408634485630c5d402e34485632c1d3fce05482609fab0b3c25b86310c5e15ac3ca4fb381ea03dc2a1854500493e3e2ca86629ecb0744b3a405580aa402a7a0c81910193bbe475950880ab01547774f0d81ea03dc094805f00493b2607996d88a53548ca84405580aa3c32061c18100d101567648fb300aa14a4061481d80b60a040ba4529832607ccadc840f1fe501567c7852900a9030e20a903880ab030cae0952700a9030e26484b7080a0e7c1e283b920564b5c7ea405580d6011c7c78415207220747a080292b82202c4048297291e030c47d840f1fe63d94ad680550b1240ac02490211f653d960ec8029099212dc202826502c2)) (q (ReplayFast.packedGroup 6 0x4b0c42ec85d106157be02d8178abd30c3ca6181a52d122212a45d48b0c19578627a94f8abbf0c44ae7d7051d795736a1e810aab930c3c1888b3cab872214addd43b25d956de29795e0921b2434adac05b022556a606080ec9b730b6c166825a96bf36e405e8b5eab4f08943544fef9fde00e2ac9c25b04ba2b8601e815093b727644ed854a95bf2b7c570854aab1f180c64e558d844a1b1ca6e43998e0e0e62ac4c223004955de3678764aae30c0c0d69469044a152aa9fd2ed063659a2a9bc6ab04c154d641380eea0831c6482055278016527c1ed552387c20f8c0dc54eb861e53aaa85d461067d53ae1868cdaa9b7089417354cf8a6614bc39254c99f860982a5fc2e728d206c42a554b3ae0a53e2a54d70b26595296181823b2b69527600e80da91d723ac09f5483858a0792a25ceb11f1e46ca9e4c90f0d7d4bd628183310f6d412e35f8915118d411e32e854aa08708ec0eb50418e26152a81fc1b12c2540e6186945ea03b0c440854feb8cb6584a7f3c32905cd3f6619681f69fab031427881089f9f1804b364fc78a961c340b882909f870b6c0eb4fbf8482075a386c7030e1a152a7ddc21704b9195e11095888ca7194c32b854a9f6f0c74b114faf8ee6536a13ac3a504e9178634585e09f5715fcb874fa385e25b2a7cfc2f92d6d213e1d8884e9f370144ad34f93863a594a451c579114514962a88524879f157c1e74f8b85ea57ba7c3c3032c593e0e0c390409eff012cb0d4f798066572243ec35f10f921fe1af887e90f70d7c43d443d86be10f210fc125043d1fce09287f29eeb0be479c4f2b89ee3caa786c3191e193ab61828eac9d530bf475440f78ae603da7b8c03b2be93db60ca9038869301641a44f698ae65b3a1b6c59106d93d861de95c2807300e423c4f5f807e56da236c36308d9226e2c9889a91cb015c4724f5785e2512a7aac0412b1d3d46180966e924b017c4924f4980824bd279fc31f287650cc79f4f47acaa3d16a6c942a9e7f13dc79581090dbe02cc23a4f3d899e10d42864f3989ae5b3279ac4e908625912796c4d305ea122c28594892d813cae18f87a29e370bf426c882d287e03fcb1592ca9e1b13bcadd4ef789de0c4c373968b067d3b6627d832b0f653b5626d851e9da313a42854ecd89ca134c2854eb988623ae2764c6591d831f048d94ebd89e202f40844eb98902143a75ac50b29b21e8a758c50306621eca756c6cd0f253aa626c81009d4f00fcb274ea58c524bba750c4511181245e38289169d3b0cc428191b30f66195448b4911866252fa47cc30d066d0ff61fd83fd099509d62be802f0aa609d4aad8487299e584213ac02f295109ce13a82bf04e5102602584089147153c47c46fd8cfe5bea2dac5e70b03165c32f45258af61cb42dc43cf846204fa057c055015e1a2c76c417789261daa057cebd015e3ae42078ea0815f02bc0bb85971d9a0b5c25f859b0f6e3b542cf8ead05c20b7402e8ea103ee3a9c14c81e104d60f3a0bbc0af0b2e3b342cd8ed50b3e3ab42bb81771d8a037cac985252db63b043988ea103c201440b2888f11ea540cb6a85551d7a19c42da4525815e165c16b84bf0b361edc76a859f05ba3a9c14c8ea11d5a09ac76682e105ae07840fb83cf99c618fc66e40f783325b3a057cf83114616040bb8ec5079e3b5402a85e701be02bc2b587870c5a07442928ea9290a155447b96dd0df902be45181771d8a0f3c76a857b00aa179c06f80f505ba131407b8ed10d521cb42a886930b7223dca4289110a4a3a741b0856d1df6152c31694bd00221df475486bb045a08c40578ea49d3b3b1476a857b0e5a15442dc88f7291e3af475a8b791d39228e2c081771d8a3af41e086fd9d823b247584581879e01542f384bf05ae5b9a24ec49d02c90a3614681648a4b05dc76280df00aa06ec0e88e9d1d5200cc46d43cf9db256a402a41779ea2015434483630b220f3c0ca903902ee017c786889b06da227c1cf8ecd293e009c3958eb504ca1c3c2238ed50b02228a1e7cead0b220154344856301be3af47508051082a149476681d90bce197c37e8ef71d520f3c7608f2b079a214478d8eb49e570154344856301be05942c48ed51d623c860cf902a9def16442ea94ab1dee3bea78dc3b51e351bf60cd86fc9e3700eca4794852bea3c6c1f481bb2041149620a85251d993c7e78f8feb1fce0ed47e34f1f9e3e3f3c1d48fca9e3f0e8c1d090049b77158401d8dba9e3700ec2b095089e1310747f34efb803654d277bc4bf05ae0b7426286ff0f6658143544dbbaa22520ca844845908a236a513d4b511b523be447950d29d6511246ad49d0f05064614f80d881bf01540c880de8bc31e1c1bfc3510fbd064646a8a270b220dfc0c888ef0bc23dd46dd8181081a3dfa6ddc4c9097e12dc262840d2965289e1bf819111de3c14344856302fe175c3ae8f5691df0b5c46a85e10c6e0644344856302fe0b847b281d1007a3c740a788ef1e36289c2eb82a503ee0852513c6890ac6289a477c56303a23c7434488ef144f14e4a85862e91df158c0e8814f1e3a1a242eb86cd2a1618c246ac1910d12158c0bf858f2056175c782873d1eca00f478d45e183221a240bf84bf05ae17842f3858d2a7e1bf4782875d2dcd1bf62c685e70d12158c16782dd024e3d940e8803d0026053c31696d12d6609722f0c19106fe) (q (ReplayFast.packedGroup 6 0x4c4c0c090dca1734cd485c8183030e432a85cd0b9030a4b0299ad2f72222060499a5811860600fca6456e5a8765b92c07c48b0912386aa6fc56929bd603626884cf171d602e17682f113c1602626884cf1bbd601ea24833eb00b14ec29786d2b0070564987580189162e62b26c2f12c995ffea1f88d8a8871434a21810aaffb122c6f4426f862a09babfdc8af0a1d5fe624097f78916398abfac48b0e71115e2728456a93b12042458df2802b0054a4e57f39eea5184bb5568986625a22437c0790c0a21babf8c31b1d795fa607997e902255deebbd8942ace7190417c9672af5f3d54b338402a89b12dcbd780de90bb587442e944cafdf02f4bb48ebca8df3e4ca378fceafdb51bc3c14b9f8ac615ac3b24b5f973e2d7abf5c56328f11b562b986d4afd30a2417357159bf25c546fe56cb854e5b2abf3c1a503bd5f96198970b2d3a036abeec285055d0a2614497dcafc7443c3399126a3a746b48e9818720e95f8609680210032035c14c57df8c4a1b2c3c95305a60a599c3c8568981e61ddca349688afbb0264352822aafb715ac36d54a1a85a3c32062c0c529415f6626c97c6afaf060c88257d5986a04c465b57d385d608dabe8c701087e11c2351c59b0d455f3e0d282f310d11e1617b8784aeb30c7cbac9630af9b50fc7e757cba87e1dfcbe4c85b10d208bc0e2578bab1e393c65d86051d19563ebc586012b1d5e2ebc58cb69d4b0c1c75257c7aa163e2ab62c8f92d8a09cabe2c30705cd5f0e2b7862aaf831c243db55a9890e56a2163c0a505ea3a0c11984a7058d3a0e17a80a51d063e2abdfc3132f695e3e18f978eaefb0c4cbbe444388861aa2b64c2192d915ef63bc822905cd5eee29f85450cbd5ee61759752af6f0bdc7e757b592423e2aba4d7b52e9234aabdac64f0c7e3492bd9c61f0f21370e18683131b855ec605e80ecaf5b137cbd657af8be65a0abd6c6232dcf1b2c3c8558186565b9a35bc4df25de1e5430a86232b011abe35786b70a595eae2c8854aae93190c747565f8f725c2a79cc3292e9121beb2f885d1e710b1e43782c682d705aca355767aece20babd3c7c12e15550ebd397a4a9430c6437b95431e1907ae2b594a082a715a40a941e783d60b040f357a98be6100abd3c8351272518abd2c4d91f155e8e34191b29fab0c5c7ea57a186761aacba6579f8e0a1762bcec3192c655d5e41680feab2b061c9c04e9380825652741c82f10de08ca73fc4bb08011b0e3618e930dd63a0a361c6e90dee39fa35ed7571109148e36185230d795e6e1899632af330bb40e250478cb6411ab6fc82b28665b7abcbc00b01515e56a809764af27097401e825aaf2313dc18f8108ae270c7cb8956fdadfa385abc7c33b287a5bc2bc6d2f5050a2442bc5c60b1c955e261c783da836706cca5d56278d56589abc3c5690aca097abc2cf5508055e0e178942e973f030405d8b9eaf03150429c872482df03340b7577f8ad618b2bbed42d0f495dee4858674a86f59dc18f84f7286d5d9612c976502a15de62b7862cab8b1decae257778ac6175cbbac5390c595dce06680c70049536e3bc94daadef0c1436696f6ad13137c97786152d115dc60598910aedf1ab43f5574182b25d02ac5c6eb2b155db622084caaed70bb419e576990765d9e41380ecadff0ca4b7f518d89ee0c7ca1d9433231959961959664aecb09642b9825caec70ca4148576180ba036a7f3c2211fcd5d160d29744aebf13543008784aebb096c2b79592aeb7548c1735759928a20fc75e5757a8663caa0e3c85d038d5d562b79478aea70c4c19e415f82c2057cb2d55f1863a57c20e1c1a503855d462808112ae9f1c24149574da8924b2aba5c31d0c8207a2ba4c50101a2044aba3c59b0e415d16321953e9007200c4a2574390ba070a5d6c31b063a2eb2ba0c86503c55cfe32a87b0ae7b140ca2d50d38b1a434ab9dc6931fdd5a263ba8eb12366140c2ca9688ae7314f42a1865eae6f1664330573586061b443128792ae67164c2eb5731aa6a20eab97c2fd28995cb621f87010d8e569ab95c06525e95ca68d992f50e8e1f9ab34c31f09ee59a4b3b5727874a43d2b74c2fd2dd15c96a8b85d721a7163c3db50c1a182434ab91c9010c195ade31b96b6ae431114265571f907e2514795571d89e20c7c78680c52cd15c6e18e963084830904173571982b2430ab8bc2210e120a42b8ac6011bb15c4643a8272ae1f58f4b4387b0aae30cbcab8570b8e123ac2b80c32d03595bfe38780d105255bf62468e6aadf702cc14c56f189ee53e2b77c4d507e21e0aa63c6ef0dea1faca6356ebad0e45440ba805b08ed4306860818322415b56110962310aa1de4b6a56e9a89a4b2ca9bc09f2a6d54bea9786be921b140c198890cadcf1c6c3db56e5910a0cfab6fc4f30f455b6e31087cd1d595b6649080faadab088442a83270ef63f1ab69cf5504bd5b461818fc304b15b3e32e94d6aae3197432d9570ad9b1ee438480dd0f295b2e367814504bd3a768d986511d395ade36f87b6ad13516ca70566f85aa075ab36c61f25dd57c627995f0acd350d4084518d9e5646340845589825a5622b29c659236559161f9934eac5b12bcb28562b8ef606c4173562386060524367825aac3b180c0d281c4ac372484a26560f8f821b72b02d43d021157d626c82fd2bea03faafec469093157d6a3892caa587) (ReplayFast.packedGroup 6 0x3e842c088e7873e106a2c0c54f1ef63cdcabc888f11ea1b7c2bf88e70b6e1604c57c66d1f715b5e014854f2dad629e1f99510b1331a147ce57798ef61dd4bbc45818ef61ddc2c0577983a25de2bf3c4650e515f5680f83b31d85239e7bd8f371f4a239c7e05745ae8a3b0c7f683a71fa15d16ba28eb707623f22ba2c3a3077a3aeab45c46708c559763988fc0aae33e9402c8f7aaa633e1402c8fe8a5831cc47d64f718ef61de409383610aea152a1b5c55707da0daa2dec3ed0ab216f421c4f61886a38b630088d49aab15fc2dc449d8afe12726a7c31309a2626267ec6411f5d322e18884eb29e529de043974494eb0bec30188d4925f1ddcab8489989d61344a214813864e4b023fbc30509ba59723d0c0370abe05020d6c303035a58ac33146b98f421fdc35c93c28fef0ec41e193ba8f43446488783a92201148e29193bb272a0ed49e146b9875a4f5a291c52327520e849eb452387060ea4291452b8e961d0c87187490e861d2c9bd86b90a561d2c3a187a126c60f3495f47a18e861d2c9b8840f23ad030e01680c28a571d0c3a5874926f6438c29586b981ca4a2a295c7430e964dc49aa874926f61cf49c590e31ec22274409852b026e1ae41ce83d48d73163c95f93630d721764341840d27111ae6026802f02fe01a2117c2f3045e103418a97e68c1f162ca98452b8e961d0c6454523a7420e8c9dd413799fa04da21bc03b028104de2e585c918121d0c3a5856925a61d0c39e874b0ad2159c21b8523026e04c421b85670ac615343a5873d0e861cac9c59355270e584444b88991202245435c852b0c1e0fcc8b545238a9a1cac9c5935525a600ec29187f72c2110de3a1874b0ad2158c2b38e2d086e4d549c392d30c02180c6dd4437886e1d0c3a585690b964b4c3d0863b26311e86af696870d63475c9b181f3083a4e2231dc18121c510de2e487091c3e1b7c3a1873d0e9615342e485690ac6159c7168437125e372438787091a9e0bc41898d5514ea29dc19c935527164e1c96988850d6218042fa94331ee21e84449863b0fd535562e484371b921b7cac84d4f9aaa56446a7492f845a15349aa938725a61804301803b125d586e178961a92432484a145591862613bcb45982e99171d246454e2d8b92171c70c8cfd8e861d243a5856719174dec9aa83bd21c521bebea8d76886f159c2b185c70b921d2c39e87490e86322cc51820b086e38b464a820119fa100c17c886f1c2510dec519591314e04642019365086e10cc72758a7b14604642448e6cab23628c7394c8bb14e322c2b385630b8e17243a587490e864dec10598a91c3256442448e68b15b20b4b9758ab840206e2c54cca70c1638eac52c4b90a3d563e86f92d103024c52645c5630e961d0c9c387430e92322c2e485630ace6294301820b2b2232342448ca4991762942e385c9314e046430186012b1e082c2448c8aab1f082cac758a78ac61d2c3a19386b14b1d2c3a4874326f55e5e00b9796ab23136cac8851eb1470c043c958a181760c5c989589f8606050ca64504386060b6c821589d89b2141ca4392caab8f5cbcae38108b1373e2cae38ebcb08f13a41789846b1330bc4a788ed0ac8f0bc430196472ed5625e366984eb12b10c431f9893a856624633b988f9216238ac46c48b0a1d622e30f87bb0f21622618087d52cd9621e19787b0ac271854b095885863e58c2c41c2eb0675585e0439616b1031efc911447f89ca11fc285587f85ea03fac1ec31d1d695c5e14f971684eb013413a45e18ea61782befc2ef30795b0618397de9fd706d47f543cf806e0f3a221c2f52d8108a611484428563061415848818632220246ac4d111a961f62448dc8b0f70c64669586585de6192bdec0f52f7961e63878470ac6f13a4b1b850ab0ef119c1cd5875980a2fa4b8e8b04b0e712042448e1499c70c4c187830d19c561c687483b7222161be12d961904b161b617d8780b0d70be4080583d85f260f2c34c59b0e5123f609488fcb0cf3dd4635586592420402c31c4e909d613945d358618ae20e02c2fd47111b161761888ebc92470c44491585b86660b9ac2cc8df0a190e6e02e839ab0af167c2a5585580ca11c2995c18703024caac29c1b70be1435686a83a521ad4d469a883a726b56046c08837aa7cb1e0ca1f831327c960dec1a90e9306e4442c28c52f0735613e1828798b09b13a476883132c6f58dc46e584b89d25962c24c2d30592096ac23c31329e561162879843a9de0cfa04bc097015161061eb836106e6152ac1fc3131f5d60f617e8c86b0770efc9cb4fe781e63f9ac1cc2ef020160d6c1a93a3074e4ef2c1bc3a521ed60d61d983bf272160ce2678d00b0631344562582f85e25d4ac16c56f0c6560ae20d8402b05342dc1bc92e90ae2097aabfc56b2afe18cac13c5650ad2096aaa0c5672bc509deaa08276b04b50f4bb558238902378ac10c4811cc960460209810b03f0c14b5987989d6b13a475a581b8446606ac0ec61b0c3e0e02c0dc2df044a5c82b53c0b12d4e0acac0cc30304b952fe18194beac8b59149b458179bba3dd46425815905a3dd2c09d3b3279a0ecc88156a786561eda772cee500a957362b68378a9f70b4c1648260a66b0fcc645531389d65a9c08452cf86225732960d0410f6d4ae63bb822129f5430e96092b90306061c86152b9a162061495c52c1a59e))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc3018c989c23327c30186851ca526ae3968733202a3ea4ba39006841338447759499041226ac7088f19201254c44d9948b201a15f41ad89130aa6629ca4788f729620fcc809877519322a3471f85fd11a6180c35685b2a91706ec4d58e111e3240242a98913201a52b480885e30cda3bac1f9948b314d52b67088f19201208243bd8777295954c62a989130ef61ddc4d9900d1dd60fccc53889712023da40dd98af202252b63348f85030a3afa7b4c1451ed23ea278cce11293215a4c5a85691c2226aca4c838312261dec3bc8127201a3c6480885830bc652b42a5858f0b2640547c295311dd604842ac835b0eee0fccc5388932a1a1fac30795a50d261b84376900720261d5472d54ad9c22403478c90110bc626ac2ac9499122605143bb80132b3206ec77583f3314e2a8c44b863f2e453c667088f190d02406a78cc77b0b1a1ddc32f4e118ef61ddc2e58e110b1a1a0c32f4e11935638441f683ef293226cc7784e119c22103c7854e119e3252641c18913295a3842a8dc75f0fbd52b62e58f192c1252644da82090ce63e440c28eca9e33172c342840f1e3119a60f985990cd13bb62be85532e193b76a4c89b29c230f5c70849b58ef61dd4be149b38ef61dd44d949ab9f9a103c77f4209935652643bd877504123f5c4d9c56f317d08264d58fcd2932244c0a282091dce301a104d8b71356526448981450ef61de43ba81270ad226d4a5682091fbe163c2a589b7134a18044d949b59f9a1dec3bc89a10a96163477642098ad226ac7e681450ef61de409394ad1dba26d43378fdb0b1a08242a54edd824e05144d585691f9a52641c18edd1dcf0fc477354ad9f9a3f943408eed881a3f6a4dac9b51366546c61e49b58b9a17044da854a9dbb1cac36f877b0ef212f43ba877709862694c60854b08e2123cc5c8fe493573b742b48eed2932244c0a281270ef61de43ba8c09182e30ac4d586010a9617046134edd9dda3b74a4c8913028a1dd4c59857d1856305c30094acb16740241f68c169de7629c7754eed9dba5264489877b0eea3bb4806856f0c5619acc5990090afa52b2776d49912260514c5d98c3181226ac7768ef320593bb63bd87790eea049c2b78eed0a96170431558c3828a0fbc60b58bb8b460e0c48981453175630661086e7183162fe0e88632b17b0d543ef58b98b821f7276ec14529320e0c4898edd1dd662e4c5dc3d7181162e60a298b9201a0fcc60b58b98ad262d63bd8775316618aac53c035314d62ce343901a9dbb3b74c5a98b29de715a43bd87751de218ac33e840d1de562d61f783ed316a3b8ac5bc38307ad62d60a2803d0ade3bc2c59d499028a305a76ed499028a3ca460b83ef1db95b862e696e0b163093c36d47278ebe1c9ab9bc7790eee16741418720ac131dec3bb81f32e6d00f601e9608b0af0d543f15847a06e1cb482a57e78c86193c717551b8b86152a489c39f2a3642dc48997e7075a0e9c7e657e79d7e0e8475b4913873e546c85b89131d763f241dc8fe8aa370e7c20d9499898e12d42004fdd9fba3aec7f483c31fd93f767ee8ebf07523b0a7eec3ad0762401a7e9d51b1d7e0ecc7f44913b08e5f9c783839f1fba3f4c85b890f828a131c25a8f1d0809001e35f890f12261fac40c800700f53f761e298568dab1cac3bc87771fa21b54a4c8fde8dab1cac3968fa10daa3f72c57c5e30cda1832c2bd7e7073e106c7e65847afce0e7c20d8eb6afcf5f9c1db83bf1d7d5f9e78397e71d8d3c1e09385691e0d5f9e1dc90088b371de43bb859b2fcd54960179524831f1dec3bc836330ad05160c78144af571344c2357798ef21ddc2ce871e828b06640a240ad807a02b2ba3c7790eee1d34a4c56d78ef21ddcba346d58ef21dd436a55039d7e0f0476154998b36119438f4f7f8e66540a36ac24f0da91c9e1a987269ee31de43bb871f0e42111c13286489e6f3fc4818840d20113c9637390588c9319243074f078ef61de41b197aa9dfb172c477d011083a3c1a2e5c40f081a3c420a2ceb31ef605147d08f711e4a3e942c885971f623ee44778f710b2e3ee42c88fb10b9623d44478f7f1df9172e7b885911f62172c1e28fa89e4b3ea42078efc8b973eac7da97790d163f120a2cf7b028a3e940cd8fb10aa63acc1d3858b005e012c0bf92eb0cd65de47da86731f51160667f863f19f508263bb9738828b1dec3bc812706c605147d885692f5505167bd812704123acc02585cb1f8216241b1817f077e05142cb8fb90b025264477c66b0cda5de47da4581877e00bc0259548828b1624759802f02fe1dec3bc81270a9615bc0a28fb50b0223dca4795251f51172e1b1817f0ef6131c3bc82e5097a12d43bb92bf08de166c351839f0e521c7c2a685cb04ca1cac0b38fb0841305fc3bc82d90eee0b7c147819b1d663dec7d88f370afe08247e08f252dae3e84c5788ef1f4a166c072872908ca3eb2c57c5530ef21ddca4c85b90cd61cacbbc893b315e3ed2477c57f009623bc47a56d79ee216547dc84bd024e0d8425a877b098e0b942ba86a31f4a10347d44f25877e0ecc7d08fa50b363dc2104ceb31ef63cdc0cd8fb102fe55e444788f504123c941cf83bf08363e82792c5251f7a05540708f248b031de43ba8553077e16e4292872b0daa3ef2104c19b1f623dec0bf8f372af22144a478eb3041207447da8ee32dae) (ReplayFast.packedGroup 6 0x3c5453985430a7a14d41b1854706c20d9c9d0938f06ae3c449cb83d30b9a1d0c56f939f08962b3c23884ff15ce5ce431f939c86af2aa41b084d90ba20d8c5548361271e3f2c7e693a109523c5426c877d0ee20d5c270945b09c6143446e88df105a50fcb978ea925965c240188557152601cc2fd83eb118a024434a844910fa10f44a688d307161fe2224c45108924e7c3a2939689532aa426c8eff09523aa441688df068112a65548eff09521364273850d11be23a4a1f88052e1217cc1b0840327424d3c1a9833f1481174620184e70be61434a43970889532aa477f807909521744574820d13bd17465548eff311a2aa478a807300f201dc1b093a109b2237446f943f25965c2444886ad07d617ec794943f2e124b2c2ab882d2e5e2aa477f8a7309b21dc42e8836306c24e3c7e58fcd0a8614f429a83570a8e139c46280911ed20114449931b024201642c5965a9ed3024408f87a110861fa41c4887e8ba30d8c1b085d09e531df41aa87e69e33190ca3244a985fa13647b08fcf0c0212a44414f1586c24e847e68fcb1dcd3bfe77f8f139dba29ca783c09f2e5d3bfe5398f07155212641b08ef38a3a4e82554ca7315523bcc77f8ab09e2312545584aa99d863bfc76e8f0715622aa4788811914913c4641c985d022e25da783c48f15613bfe2148edd09b23bfc781c8df287e5c241b085f308062a4a77fc47d1de13bce7758a929de3139c2854eeb89b626ca773c5150a36516a76ec36106c60f52769c48115513b2e2458abe9d870bf4416943f2dde3aa275bc48b15353a2e214843115312a6e2148a9a9c2751c4b844e118d56027cafa4a678a3226d63bb84fb28b526ce1b28361080126ae1b1836107860ec49c749138b2a19fcaea490f878a154c01795112a4224023f6c27d0fd9240e29785390c5d240602383c500d123b60268529805a14a2451c5550b6d224e094854b1df6004cacb472785f6180c26887828ab31564c5346d58daa2c442d58b128dab16bc2d88bae8d471a8c61b8e8b0b5e389a351c6a3186a16ac60646a38b5a16c47124681a922137408d4669807658422d9c70b08e1166e960965d20490dae17e945f2e110b9628e87268413200caf84145841a3d52000c001121e505a02fd053081a400a000c913028a049c00089ab04123c1c2d982e50b3e57b402f818f04ca15cc49894a3293e0f74223846506d6166c7ed84151dfd166ea928893291e240c47b859b20921054789459b8b361054826857b11d9166e7888f150e5a228a172c2091e0e000409382e506d60d8c3bd87790eee165c2a594730d0a40da1b5cf0b082a40c2172c5b313560004489867305ca3df42bf818500963eac47a888f2b5a3b9c13282091e0e526448981450eee301c61083dd08fa166c36a8fdf183a1bdc2498c1885cb00042d98673041226aca4c891307da5494a4788f71f563dec1728f970cd2519c1b5872d1f125d1c7cc46698af238447ca45b3800216cc76e8fd707de3bc22d9d4990b6626cc7eb45b384123c1ca4c85b3136640b22d9c9ab005e082478380010cd20f74a4c81450eee154ca838893291e223c47b85b318423b742a985b3041226ac48986811f2215fc0258d552b5a0994374859b00911a062a985b30412244c093818f0ae640f429280492e8e3ed22d9c20913560004a4c8913028a06144d98fb51f220b94ba3805f126240f4024903b0af61cb433885b28cd3082478389ab2932244c0a28c07136640b40c294a31f210826a4c82090cd226cc7fa466984123f243408ff10aa600044d583d706b2526448981450ef61dd43bb83ed2a4a384c5338c071126523c0c288f71f4a3e0417286691ff63fe42f185792ede228a340c9ab04123f2401780012932244c0a2877b0ef2049c2b489b51fea15641f69511112e240435181bb1d6e3fe42c686810a9619ac535951720061d6c1ea4eb78cde56ca351c2091f9200044da8ff507da26ac01789130ab25444449856906b205143bd8779024e4494acc80130a961a8c7fd824f1f4926ae10489ab1e0e3aea340c77b0ef216342a58a990d02400a4dac2091e0e52644da8687200526ae10489ab1d753a7e20a8f02935752644d589b31d950dae1b58733291e23dca334e11b13238ea4d5c9ab06c6000448981450ef61de40938ec71d9e3adc2cb854b0ae63b4c7088e9f0ce6153c5bc948f11ee16cc2bf8eaf00be24c2708c72d0e663b5c76197471d6526ae00084151d451fae3ae85d68d4715dc2c6858f0b263fe47fe8f810bc61a4c09087ea85cb1de43ba8573316100e623c947d1efd0006a4c800113664032000cfa904123fa478390091dd6404c4d58fcd1226051401c8f852bda017c1419015000224c480840018af61a4c2a983590bc6228c47b948f2bd60004b08403984123fa478390091dd6404c4d58e111f9a154c48980390a5e0b9480886a311450b9678390090aa6244c17286a391ee523c77942e58afe1dec3bb85b30cd607f433040399e0e40242bf81210aa60d641b18913028a1dec263877905ca12f425a81270d4600f42a590151e52165c349803928624042775c7790eea15ccc588fa89c2308247f48f07201252644898eeb1e3240347088f69202538467088fa89e331dec3ba982c9c2326ac7e683f31c221dd471f4e119f9a154cc53948f11ee228c80883f3203638443a390150af6)) (q (ReplayFast.packedGroup 6 0x322c4b749b3aa622bbc2a18535136618ba577c5430a6a51f431743ff8eee13ec28c85430a6a18b41b2836128b601541ff89dd93ba2bbc4f18605153d54fe2a1853d0402198aa98c5430a7a07f4331552589ba26d2a6cc7bf1d495356c48850ea9635a8cb5054ad860a554a57dc1f115f5529e1b1836107aa522aa4ccfe127cd522e2248a72a91318147cf547d89be18b2150c2a10046006c48897e50f722b12a39c2f11f9d51c647488052841519e17894fc8a8f10c464542a1aaae08043bb83250f8a0d9c011801b2d3a035c150853d294e150c33187b10f6a519c2a3822b097e150c00f834b041662ac17354678a6a008c00982a5041e082c0a894670152097aa33c36306c21cfc39e844907aa430c4d04c8b89a60bbc64553c989a24f22150c7c50a8614f438486dd05420a540f98662a8c35f344434a0583e228123a2d1b30e8a4bd24e0c36306c22704b5283a51f130ecc8734a0b8eb61d2475849c186c60d849c7837127690d9e4e0836306c20d9c2248a0b14e50d9e4e083670a0a0d8c1b08f89092d517e19a811a86cf1f041b35431890202f498953c985e2322a9ced81511bd4c6e214850c953703cc98d49c1a73a0cd4282811b01e64c6c26689c109ce2a6c57ac48b157f610c2854a9b83e22bd24e0d39d066a141408d80f32636279c26689c1105a237c54d848b1de12a6e54d834093834e7417784cd02022a4c03c8abf273a0bbc3dd850506c2122c214850f27ae3f84474849927ce2014911862111f227029cfc3312d394e761098a48a72b57f44885391830201129a8d4890885263e0f8898ea69f0294076534d8852290298dc7772e794b0618386210f2543be11c945d066d279e26f89e686cf5a741988366a1d303c4413888906753fee7fd935121b90d9e1b1802300360d9c3e0922309fe1c1c06a847aa1ab0694826c0872a7d40f636f960a87f310ac1fc503ba8923ba2816c15104bd3f7e17f8fdea02b137cb7b50138d9a4036182825c9ffb0884195974e9ff743541d983bf26993fde1b283610c5252027fad46101fd3f869d083f322fd3f7e110829b04b93f6e17888f89faf0bbca894143854e050c12f4fcda912143a7e5cf7d01fd3f2627388c49f1317341eb4f7f88622bba7bec82d1ed3237c7784f29863a58da562c1f115893c7e1898eb49e2b061c76d4f138c163e7a769ced30a153b9e19597169dbb53642834ae988923b7451d4a7986225fca27ecedd09f9279e1b283612d3126561b2836103e22bec26e962114f2279c4ca83112fe65a645514a9985ea5efa543c4d7313529e626e877506ca0d9c54c49af935e107420691c6935f4cbc20791ca93570bbca17489389ba13ec3de851e89fb112427e8119147513f622483630046006c4d58a811dce2ba44498a870fa6147c27c84fd14f225a406b80bd253226bc9524ee788921f1c27d8ae90a3d26ae22489ab151613ec574851f0f7a224c5434ae989ba07c454349ab8cd6150c29e879b0c7e5e6c32f8947100a2ba47898ee713564fa426d842b14d53c4e3ba982f150d26ae574836328b63b9c27e93e913564f2a574c36301e6403c4d58ff6953303cc57449dd9e262a6430589dc9e27180430189cc9e2313e42394a6183e22982781c4dd1c2713e428f4ae989fa132a573d7fb126d2b3ec1a83b1078e0ef49c943a387460ebc875444988920d8c1b08acf21d243dc1d09102959f0d8c1b08acf075a0ee49c84acf86c60d849cb83a72765282e2e683d2935f13f44d5ca8b12d2103c206943686af136cb5c41f186ae07c44a6c94d06c60d941b389ab0ba21474289851907423ffc80184ca93570d8c1b089af1e3e26aa4d7c36306c25d124d5c36306c23b9c291494d86c60d941b08367113a148c28d85152e8a3c7c265489d86c2147428985191fca3f84a2d41f186ae07c4224c9ab06c60d8457341f186ae0e7c29e853506c62b3c0f883b907420edc224910115d243e2224cacf06ae07c41d083b906c643da0f8cacf135e07c45584371877e5c9a0f8c17f06c2143c46f882d287e1124b978ea925965c24018855d0be6100c1b8889d03e204f402297a51416050c4e6821112992b3e1b08acf27420d8c9c7939706ae0e7c29e853521ce0ecc5749398959f0d5c1b18361159e384c9c98eff878a4392709cacf06c20d8c1ab9391272a14d41cf853d15d31d6c34685d4959f0d5c1b083ad21e60d5c1d583ad06c243ac1ab8acf075a0e7c29a83610eb6535420690ee959f0eb41b090e8935f0d5c1b18361135e2b3c573cadf21ca0ea48734adf876a0e8c87a4acf873e14f429a836306c22b3c88190e7221e43d41d28ade959f0e7c29e853506c62b9c1d083b721ee440456790f895cf0e7c29e853506c60d8487990e921ca0eac56790ea935f0d5c1cf853d0a6a0d8c1b089af15ce237c4d5850f07720eb41e2939527222b3c9c949ab877a26aa573c35706c250fc57397090be6100c03389a4935f0d5c03389ae95cf0d5c1cf853d0a6a0d8c1b08ec3089226ac9d0938f07664e5c56fd6a5159f1d6c2ed4aa99c265cba4efd85f1ee925363938ab890ff21fc9e4488389b2220cb84435786ae2ac4449caa91e26174628e85130a32405c80d945a89c320e4254c2ff0717088414d8f1a86af2aa426c83411e060d5c1c588df089320b4a1f8ea907e65c221c5caa909b20d021abc4a91552) (q (ReplayFast.packedGroup 6 0x28ee5029037143b0f1c76d4a058ef61de42b38efb295527de76d92bf1e963f14ba380e5205127b6b0c8f30927716543bc877712761ca4223838d075e14ac81b4407802600047bb877b0ef23b6c0c38181206e3e7409485931eda152c2b38fe520360ee4171cfe5208a00047bb82e3098e0b4425a8ef503ae101c0e0933493cf0b6c166825893bb17742c781370bb1274e318856d080127363ba87770eb61f7a4e5c7750eee546a4e3d0d721ba0eac86c49c1814a2f8a4dbcc250902308a4dad8231bc92656007956692cb25944ca917907da45b24cac3f1130b0fcc9cb4965a79e460c1f793a48ba306147cd4517abe250d497644499d4a1d447ae43678f9a59b21b1c4d3059f3b44150d4ef12f907c6a7688de826710b4bfd401b89a2519a009c2a11562004c00d8367059e139cc18850b11ba50cc10289648027006c4f381f105422ac4009811b0a0204cc2148a9282672ac4167813306c6112428b87cd09324ecc20e93d08a2f04cc1b193bb09fb10749f44449a3d647d43e68498859f112476541f1803607c456289e7054213345588367059e2374a19820513290b3e1508ab109ce261428b850a854313f428c851303e307c4a2d8133059d006e09985d1003613f428e85190a2626d416b87b480371744009813315620a8400d87e7132f46cc08d401b956217441508ecb0026046c00d8997308a2ac24cbcab100260a8409992f5272a2ba24bbd843285517460998363132e13f408b851d159625dc55c863f0ba250e420793ca932f004c524801302362ae455884d301e62b143ba8acb09d20c4c4cb84df28b6140476988dd134b50ccb1949a189f61eba4cbce8b307e18fc55c4995959657c44fb496592ca2bea4c2c4d30a1a142c6458e8a92fb0bbcba9401b9d163fdc00d496f86561ed24b4c5ad281d004e105801292cb57c4502494d8a0614d247ec4d30a1909de10c82769007122cc1e43a586420e923d8c29b2989150e2748f928a7b0c7467e45358f7e4b7228bc47d29150e9614d960a86cb0c7c75e436189a261b2011d0c10302061c99f401f864a1ec2009c0130426006e1b2836108022bbc201401382322ac44018ea1100614f429a8013041e084c2ec40138a8614d400982130c5d004e28b880327b20d8c9db836127360e9429a80230036004c00f8201041e23f40a894a91341145e28b8803026617cc4b28969138225324b4c7d50d1d259610989dc8a2f17cc401853d0a6a084c4ee85d90baa066c3e88517008925364e58a6b0c0a2a02401c36306c20f5c1b1836110060f5228bc36127ce3f8428b917e900725942a18535042618bc40189d30a8614d4317853d31461d544a64965842614f429a875b129b083c2eb489da21e0604999480382322ac41098e8a8ffb1ff43c14517838227321abc3ab1dfd0b3e77e813306c63fe474f8fe883e304cc1b197031e023c24807413383e204cc28b8ab10cfe0d5a099c9c70266200c26c82cf153d200e26b81338266145c55881f1100619644f6811712ca4bb441c882d041a2962401c133100625945328517156207c4520896f113a2964b108a60913b0c7c27b87730a2e2ac427e8637105620d4a1d943302121e9c21383df147612b42478453149d04ce28b8ab109fa04cc2e848038a2e045c55841338266200a167c517156213f428985190a3a07c43ba945b059e19fca4848038a2e2ac408b81f109fa18dc4a6889d1006123c4ca831312d224fc416983907de2a4a4b4d6770f4a13bc4be4803951629ac4b483ef05de59dc4018100826725bc0f8851715621f1c29a801b00260d8433f868304220834498898502a226944cb813307e20fb48b7915b03064532099c01303e2083429a821102a2006c498868306c60d844e6813325aa0f5c53541338a2e07c4335836306c204cc0e08a1d0306456c4db915c943b145c0f8866b06c60d848b79175136f0e842de49a58a2e2ac427e805514cd265e4d289b70c16265a4f1c31330c925be28b8ab10ba213f2224c47d08925b84539451792de287431b84d3138e60fc28b49c7842607c228bc51709a625bc50e84e90c6e3ebc286831f13c6271c79c896492df07c428b896f1d42322c50e8637022a4d34269984c92df145c4b78ea1885210b4535496f943a145c0f88637191625bc18f84d32c6d25be214896e991711f4b708eb6954744e41f79210943b07c434281f106ce145c551842903e20d9c28b8aa306c219fca4c49e386260c6450e49c78ee618dc46e88df2866525c3d2879f0626290452783df13673a84210498f86323eba4abcfcd0885145e0f889e715890ffebf6967683e30d941b0851703e2137c20041f192ae2ac41ff81f11efd255e775851787fe2ae42158a9287ff145c4d995312e72529c4ab83ff130b1374a9282cf2921255e4c289b32a7e54c4a53847d1562263c4e38c8b12ad263e28788e9100a237c0f8898f105a0d941b089e3290251f24f1c36506c2520452c498f94c2263c4f1955386225daa54dd38b27021cb49c649d393ba4f9a4c2d5312e72529c23e811715622a6c4e984df1589145e4d9953f2a625ce4a53847d0f56261428b8ab105421f9c26f89d38a1e237c41689d31eea2a4aa3ec50f11be20b47ba947c94b3271c7ba8a40930b1ddc54d945b00aa5ae44ee87bd1562261452c89c70c0a29024c2d47d191626143028956a8fb) (ReplayFast.packedGroup 6 0xce20d3c039050600ec0c782e5080e127429284b5000a099c134876f0eea1ddc1588e35182a0d446e982f1067222140d38c9703f233fc0d58878834f069c43c42b18afe00043b786e90b7223d447d888f052e102432381ab20223dac016813f11b6240417982b0800b099429280010eee3d3c7c28f95023e1554338836f0af2228c002804d11ee3e042b58f990a5a57ac2f18f910d161914717452d8eee1a4c37186ef1f2e1d4c7194525800206140c38f4e896b127420382e5007200ec141818f00021dd43bb84b51ed63e541a885550afe012c0b395ad0e56223c3ef88f50cd6228a25ac49d080e0b9401c80010eea1ddc2bc84b500961494ad6857b111e01147b988f506a219c43a38fab0fbe1a2c7b344b5880e15e424e82e5050600e4000877b098e12d43ba8f4f1f0a00b433888a311ee521446d81bb1dc204f42968f9086df00047a7802d0af219c41b745258af200043bb804b2b5a223c47a85250af601147b786710bc23eac7b3457b8af256b444788f50eea1ddc2aa88a302ce0dfe335872b06fd127620382e5007200ec141818f00023afc7578ecf1d5619c42aa8183093a3a8a2b5c7472dad14b634589d30c5912760f080510939101e01d8ec7007600e4141818f206200047b18f8d03020b9401696011e150b9601c803b05ca101a239d7cf110d063e3ba877706a21a143ef89cb0e561d4c3a3818e851b00042aa85511edd063e3bb828d1fba19940ec818f08e63aec75f840f1d450a36000877b0eee165c33081d9080e063c2398ed71d563a8c757857b0aaa01440c1828c88e711cc2aa802d030e15ac47a852d111e10247c2456b9aaa16e42bd8f988a5b23d447d888f052e10244808ef888e700047a78f6f1ee60614204951f0a49063e0008f631f1a40cc785858900a23b1c0c0818e880f0f3c804901f07863b1a1e7d503078a0f1c803428380720a0c342960885070a0c01d94a3079e101c2e586711ff10a0e01d94a305063cda203d031081a3fc2141d4a305060f3e4778fe88507528c14182e3800210347b58f831d9d0a0e74f8ff883d75ffc44341978afa228a0c7d5f3018500ee01d803880bf017c68e863f1a45017e32786431d0d015ebf3858080771d740cf94c08073101c01d803920063b6c1d6901a807700ec81b803920063f143bb8057088e063c02f8f9d032e5de460a8f251821017e7e2803b206e067c02f418f8e961d8482c844b2051017e009803b206e017c829858d00ae111c01c900300023ddc3bd87790eee267c60a854b0a9a159c7f281eb10a2511413286f70e52416202fc0390c6e017c80d4057807640dc01c90031f8a063c14190530b06015c453885305c63e7402c8165033e1ddc3278c1485c712f4261927308f611cc3a6973680af183c1c68f9d00ae49cc7a542838026063c01d90370072400c7e280011eee1dec3bc84bd098616340cf899f0a9615342b38fe503d622843078f9d24e611ec09b973683d7523c334418f807640dc7e2819f181500ee01c900303d600e4801803b20520ebc2be8fc500023ddc3bc84bd0eee130c1718f9d0b32063c48d82830e821ca476d9055088e061cb71958511e50e562258e1485c70ebc0008f770aaa060c02c82e320b25b74ac295a485c701640008f7703060ebc2be85550b2a3dc43958d5502ce23d4132950d127500ee76d8fc5031e1d34b9b8f9d007600e480183b31ee216540f5d053081a406a0c7c03b0072400c0008f7720b23b6c016804d0766063c7a5951d11c9063e01c90031db60ecc0008f77005a416401d857d0aaa168c1ad811f0eea1ddc0c78f9d05c6556c395984703d609941ca94450c92411442888530dce1b84a42852d1c6a17f446d41eb8072400c1d980011eee00b42be85550eee0f3c2b586eb03d65b8ca8795088ad719243738d9e83d706ec2d198470e560ecc0008f77005a15f42aa835b023e1dd437586e32dc6228445294852bd623ec09f85fd114608b4822866b03d50f3e3ba87771c6a1ba46ce43958ef21dd42b586d2831f00047bb85550072400c7e287770502064c0c742e3876600047bb804d005a55220c7c3b30afa30545f586f70dd2561cb71403b80023c547bb4039880e00e4814803b031e40dcab595ab1e963cc40708eda831f063c80d83c51db5063e0008f770aaa00ec01c902913ee41647e284c7096a0b8c7a5818f072a3cc47af856d080a4ba20c7c843290a223c47b95790a4a3e7482a81290ae2063a1cac0011eee00dc3bc8775027e0f3c11690550eb25552171c039205200ec4fb90591f8a00047bb987708ce14bcb068f5f20aa3cc429294b5079d00ee01d8ef520363f940008f770ef6131c25a877507de0b8c2008dbb180e06ec10889d30c6500ee7f28edb0772406a01cc9f720b212f416c82df098611f44f68fe500723d2c23a844f124a3e7414c826b1b2e0ef476d403993da27dc82c80392bf240da01cc0011eee3f9401d8fc50ef21dd42bd8731077600e41ca90551e620944bed82e293db28142c89037143a27dc502859f0b22290482c90370e623e7423e84bd05b20b7c2618f4b08ea0a64227826b1b7a038c4f68762940b11f44fb905900023ddc25e84c3140a40dc2aa8a3b2dba23d44478a491e9611d4abc89251f3929264fb8a051476290676d80011eee416481b85552dba23dca42802d027e08b407386d71e61)))) (q (q (ReplayFast.packedGroup 6 0x145c4f54a83910a5daa540c33b0e73249c39c4a7d8d7a25f2539c9870d6a2572535c7a50cde1432533cac114cb283435a8aba94c304a400c8021025a035cbb180da9477151429f87b314761eba52cc7c3273d293e18883131321292618689f6948304a4096832901a21c3c14c4a3b865e198a334c66914730294506494785de18fcb3b8947100a3ba2334c1190cd2283452282f5022e28e44c586db2e5e264441687c30b02221c47c896094732b0418886b68cd328e42488a1d154a283423e84f1017a046452280a50cd128e65068a1d023229143e782f509ba147c27c95df1549287608b8972940b137476a861f2ca127de17a97b493db134c26c8ae50f9e2be24e6c011004204b409380a904b1272e3f294909277134423f492f8e86175a492d2cf067d246e19381f6922f184448b87b5095e12eca4882cd0be1245e16482d5292212cc2f848fb879e533247ac7170dc123ce215962891df4a0491e80e121b1235617e843111a90e8e567983715be0e8c87248e5ae0a0422453d5bb105522960da96128b8b17140d048a38e0a1974c4348738902142a429c1950f65213622080c908e9204e38b8711031d1ff62408ecc8f2f1204c218ecc8f0b58c4419897c8edf5f243c2470d85e2592237dc2ef1fea25f2377c09f31591b8627f87ae8db70c4c35bc2eb09b25ed2343c2c31d7919a61888661aed20422329c7bd0c930c143ca464789f613743d981950f69184eb0b92ec81870ee406141d5805a06040258eef2b5907360e681d505cd183e2c786a5031d172e27d86648b7310ac48c45b78f2a12bc25b87b328d20e522cdd02b0e96533a2c1c02f0772012cb03437f8a720a7c110853b0a5e0dfa0cac5952922179c0ca45818e123b622bec0a52a1603ea2bdc2f11dd115ae47284552bad156639292b90e3d153e2b887988027004c409454b802652fa296c013303d149600995888987004cbb944bd80261ada25ac013208d1276009892e88f3004c74e440780265b521e7c01320810e56009891686ff004c7e3436f8026194a1a4c0130e190b9600996bc85c7004cb5a42df8026184a168c0132d650ac600996388553004ca9c428d802654a20eec0130f2d065600994e0831f004c2a540258026009209ec19d29bd03de1088205041a19ac9e8813d27ea1a249f7818f032a4be47aa93a7222a46141db8185266e4ddcadc80b101ee4f049ff93fd0e5a3bb20c7d11527de4f448fc9185078a57044058297291e23ec5bc840f274e4f047aa95b925f24cdc2bf88a2827b4f44108820d23f2063c88a81dd25f200b48c283f100d604f2141c4ff0e0e1eba0eecf55274e46141dc85592a42570209ec1c1108e04f20c7c211040a063c9f7868d2801063e9e89115030a4cdcadc818e832b061c88a4039807247e40c7c40f278100e6206841523c10016002818f03ba00e41aa84bd05b214747e9968b0226046a002c005032909de26884e90ff9001601c8005031e07743ba94a30eee09d433586851f4a0b8c7d442758a3a615a0eec1dd031e001400082b11ea509a6ab1829302e9077613494a3000a0774002877904ea09dc2b8877500020b7c168961904b21b6a13bc013031e1554002826905520a3413a82830252055c2d180010ef61de416884bd0eee0b7c261825b05ca15b42a585770b3a16e4238876911ea388c6088e331aa65434277816d1f4a1bec6cd844b063209da172c0051f6a00140c7855504d20aa41418fa52ab623dca42813d1dc50a360028fac84eb00147d6818f000a0a340ee8fa11f4a09d4158c1871d6509d613a8eb285531de425e877709861cac48d859a851b528c1344283831e09a414194a30b465f547f64283878e0ebca518eba84d3063c1e78195831e168c002800103420654604426789b25932117c4d12c9906560008f5303063dea0c7c0051d66063c01c868d032a0d544e64195800a00047a9818f00720014133819502fe09a4141822f0b2200b43468fbd1ef6012ca9980130abe1dec3bc8775291e521423c95091f4206ec2b381a70a963ed453e8603150508be016876f1f7a3ea47d28f7b2ae2157c2c5806910162024a42888f027e54241a495ad081e08ba141c18f00721a343ba87770e9e62f2134c0051f5a0f0c7d442678d1a53944ee8fa903ba099c7ee83c307720db47e842679f5a099c604818129463dea133c4c3097a11c47e083951f4907760008f52834f158c343862c831f00147d840c39ef25484b12403b8096030a002c03900021ddc20380050aaa153c14685e11ecd001624e8039050600ec0c782e5080e149425a800504ca00043b781a703ba23dc47a9485111e5434204831506a6099c7b9802d027e236c11682192f9e21cc157827101ca1d7c812426780021ddc3a3856b0e46111c3078f59005a21320eec57f0eea1ddc0ee41a7880e00e4141803b031e0b9424e8525096a00142bf87750eee069c47b81dd8b6e0dfc6aa41a784ce07742038039050600ec0c782e5093a149425a80050afe0484a4281a72bd5099e01c82830076063c1728407093a149425a800504d215fc3ba877715122a1437483510b7228e447a82f10672223c4428409286657c20eec039050600ec0c782e5080e127429284b5000a099c134857f0ede1dd43bb86930dc61bbc2dc8e331c6a305447a87530552223c8248dd30812077417881f9aa2a) (q (ReplayFast.packedGroup 6 0x26e479a9477135a268c31480188e3f5decb3b46ef80322b8a23fca4b08fe296a369c82d11be1ff2147c48b153d035650680d500322ab45338abb09a60bbc560946311222de449b897306260c344578ac7144211fc5748aa481ab035450684d3147250a44fb882d06220c3446f897314421ff45208aa481ab2ab400cc01100420a3c00c80a901aa28e42488a670a6e1524369851d24d90356560828f0032124429b85490da6008400880a9133e123caf189cf01aa5ea41b540d58622287200cc28f00322b0438f80d5025204b4093894f12f21bbc16482910e362b1a377c127129e1bbc4de8a3313be29bc50f8beb14551bbe177830d11f21bbc5bc40d595820354532471f958203545328ac100321d2a06ac019051e19a44e682c9060603544f08a2d09f20bbcbf98a9d18162bac3a087c30e3d1d0627c8c0b15d65a7438fd42f15f1035614780190cd22734164830301aa19a409387d90f86253c38f830d149e290451940d58cd213e4093969d129e3b5455040198e82035436f828f158219a414f8011004202a44c3824b0ea6258400c8ac68e831d045328ac08e83035436f8741051e13e429b801100421524096812701521b4c13082c90f661f1c5398ac08e83045c5278ac701aa045c36f82ef06762214a1d8537025200440108549025a049c05486d312e60984bc882c92df62ae206ac741051e2b0451789d4803313e400c802114b203544ae4a2f8cd20bbc00880210152261c355824b0ea62de482b9059061651a24c3c669025a049c13082c90f0a19a414f89870fb22a3a4eacac114ca2b044ea831306221d0429b801100421524096812701521b4c4b9826114e62b1c3e38eb093ab0bbc096812706762de444386ab105a5cbc04f8a65133e098453982ef06762214a1989cf17d627545634a2d86220c4c186898b15f22ba4517495dad02147a3a0c28f12ba19a414f87470e822a3c517830d051e13e400880211daa28b4567c0a9133d2a3e27c801100423b54054899f139f2a3c4ef89ce95432a844ef89e4930f13640958127130e2bc45198a6f061a279438683030be6075a4c3c96112fa0c0c443943f156a235c4e7495d92ba2b041478a6505de04b409389870e3629cc5498acf06762de444386ab105a2b46783826094e70c0c55a8a6f139d261e26c8ac7062625841818ab52c8e273a4aec95d130d2846442943313ab13ccb2c4987867e2214a198ac71e5628724aec28f066a1c6c4a4c21105651c7e093894f0e3d1e163e1969c8e970c0c4bc428f851e27543a5811709f61e143e38c8b05de252456a95df130d252626c877105de14fc094811d0032152409681272a862574508894912b20c3c5bc833b30ca0dac35586ad110a221c416972f013e00c40508261133e0b244a987b3037e0704038949f0e4a21e49738f5b0fea099410f4a1185de577c77495c313f11e163c2895d89b20bbc4ae89390f0229cc18895df2f6a28424aec2ef100a20d4774972f014a25723c2d50b2e5e027c3c286ab300e4b2a3c2c99f0f0a0c444c0895314df601c46b478589b20bbc19d8887287e1e14aef89812c8e254a532ca65147257d24cfc12d024e57ea3a5c9d5051e13ec29f8011004204b409386690f86599408b874b133e1ecc5379565015209841818acf09b20bbc55a96471572254a537c28f0f8613ecb32811713aa19a456782ef0022008409380a92f42097a4cfc2c90cd21f0c27d9665159e0bbc0088021025a049c05497a104c11d2e14787c309f619a40088021024e2b4416487b30e9602a4512474b803214fca4f87c309f614dc0088021024e147caa280a9133e097c3a583dd14dd267e00c853f293e04a409387410e7a0f7410883a32186267a568c7c30cd213ec29f853700220064010812d024e2734568851f2a8a02a4130875707ba527c537c3a314dd2b464e68011004204b409387591fe52986130875904b128963a6873f04bd275656b82ef2bbe045c4c546ef8d56221c377825e8e3f136457896470e3e25e24c8d79b2be227fa4bcc12d024e096c70882588f0b275446b8ad08e3f0c0c4f2428f8e3e19a429f8129003200842a4812d0f0a1ca414f89cd05920a3c08b80d6929f0c4c17784d9129d25861898a248f0b1c7c334878505de25e408b8a4f12c2573c4c8496186762214a198f0d2bbe2582516c9e12fe62a72512c2ef025a049c26c8b792a6e1bea4bcc71f0cd21e141778a2515b65e3c08b8978929f2de4b1386fa8f0b04a414f87848e3f0bbc08e8a2d158e0c4c38f894f15e62b5427786db12fa0dac5bc88850aae50cc3d296590bc61bcc376904a8f0b298414a471f958e0c4c38f878515ad1c7e56383130a9214fc38f82ef025204b409384d91dee2de437d86ab0d6a027c50882610592045cbf04a2d945a2b6c5199421110a50ec7ea8cfd822e2642516c31312fa2214a198a2d2c6257745124a2d95aa3c345164beb89f62faa645c4fb2d29305644688af2855304618181d698171f6476a4c0785e240e43c0489189a20bc481d889097d71f1c76a4b79ae9a0cea57dc4870dd61cda549c0f315252bbe88c92ad01c2497a574c329025204b406892d895bf137cc454acf86220c344b04acba5da280a562c4eb091613442854ab99dd22214a1d95e114412ac626989f6953f139ca7e49278e6e249c19f4a938eee0cc4a344a8b94c6) (ReplayFast.packedGroup 6 0x13444a78880825b53e4a1e942081ab00440f480d5023504ae27a83110a8a14fc29b81290a9204b40fe832f13b60bb4aef88e5159a02cc05d92d9145103562a2853f0a6e1d2c3de80d50cc607fc2eb8eab134d03563a592f1067e22243ff84dd0f7a1e5435584fb14761b7c449847d0e6e2aea008c021022e0042053c4d32f8d00862698976802307a454980d5060a004401080a7066204ac09680f3143a0ba42a2853f0a6e152409389db142a15f4052833f111a22bc37781ff135a04c4750921f0f720ad2377ca930a8a14fc09386630e4246cc321878d24ce070491440d583d20cc407987770a8a14fc29b854912a61bbc06a811714de276a06ac53f0a6e1524096854b01a9254e0f48a9305d2254c273843112b2134ca794959945a2b5cc218eb892a713444bb494f862225644c581fd09ce10c453a895291fb134c1778881982a0cf23a0d2ed12fd1c864a789fc8cd310c4268944083eb0bb4a1741e983d226ac56341e9958e07a4bdd84f303ea24fc4a2943f115e19a4529843111f919a63a5866914ba04ac093970911ae17cc60889c483eb57c4b2a89eb133a258a0f4c72112d228243f287411302281c0fa8643040e27940d282ed0672221442f81e9010e33f20fac9690e82281c32187211102282457b97bb0a7e14dc095812d0bae08544dc81f50b5a40bc50e474192d25eec29f853703fe175c4dc81270252430c3a082b2941314fc29b8a09140e07fc2eb8eab1371282657b97bb061e190c504820713ca06945069411033e4e22506c20713ca0bb40bf8127261204a49a390510aaa15fc2d59129005a012c01d8339101620244429485111e21e409f82192b59282657b853f0a6e2832440c96915ee5eec29f85370fbe282450386431102081c506c5d72cfe26e2440caf90a8a14dc44089e494132be457b85450a7e14dc0ff81fd0bae26e44f2862d0b5a180ca06499d825204ac7ec49698e420bbca178721af7614fc29b8a6314b618fc39087df12d2081c4ce85d72cfd25a652e85450a6e2714440c62d1b391c8653184f30c7e296cbdd872105d20c141838a09138a3b2c0ff89eb2be206944a189451102218c4578a1b12d2258c79c811714193b2e52d853f0a6e049c4ce85d70b5a04c497f47218eea1c824b4c087034a5d2a390ca630c7e5eec76594690e42258c08b832329c6294a390ca630c7e296cbdd853f0a6e152428b89e113d61c8450d81ff0dd226742eb89689d9704a409580f305ae3c3c4b181f7010e27aa4e6c2eb13990d2e16b84bf0f690d161a2834b28d13afe03c92c31ee9030e9029127231e4ec402880c29d7745ac9b883f1270d3ade035855b13d93ace03589ec9d5f5a84a5893df077e443a0fac34703e91fae0bf8129024e3c143f58f4c83eb07d410a463ba63218ec9694eab8252049c0114ea38a7e05fc29b81270252008c29585d69d4304a40939099246e06049154e9f8252049c9a293070302449a4acc30f0622256274ec7e12f1a0aca745d33925f6060488c49878eea084c10881290256049c34687cd130e430a71ac4d50e1938ce0948127268e4c240c091289c470bec46c860b2ab9384683681c1224d008e01190c1258e06149804dbd8d6a59326cfc30325713676301941893231dd41aa89909b3757b4c2a4d9789be1e626a9d63d2d0e1eba691c7d91c2514963e794f68517051c292428785160a1c1734b79811a013c3f4403d8aea00f2579cf4100f5065e1d9819695d71d9c295876c95d3093cad140db801e002c06d4ae58b1a15a40cd95bc95b70becc0387828da71b4c2214ad585de53f2567c4ff0e0e1ee419787b295830bbc4428887287620b4a1380e301fd2ae691f80e121b52ab618e9672839b00040e64a058fa628121dbc0f32e010dc61db8370922f1eec48b460f825a183a552c67d2fd52136280884c8f630c843d84561853e3ff221bc561086d1e8611887a08b031f0c2c04aa18c3240fa54fc0011d55057e17997c8824304840af4a9d8dd2531a42ec2fd10b92a3eae6981095170b74c0d4a7383a260aa533c2eb2d91299600094a494ab0becb0e4407853e101a23cc7c108f1293e218850e949713fca6b88a51025290627f88130f6528e627f8301064a214a519c2270d51214e3df88530a6928be3dd966c94570c943e2969c944356ec46e46478f7a191a50fc12b025a1ddc19282e6943b1dd4be24a0d94a61ff452549ed8066211ca8440c5843203124f0c32b064e2a2a4eac5610b05273e26b98648fd714fc29b87ea939b0c44b828fd48ccf199cb3c49bd84325f4a4d1c2ef1241267e3dd86830f6926461a2944d28d1261e15a82b3060a3f9a4c0c313061e281a4a8c3270531246e177857c8e971fdc3344741825204ac48d41f5859204ac09381d703fa081c2a2853f03ea0d1c1858129024e1d2c4a8874113d6267452a8963010e190c8418961a39606048dd47418a7e14dc09480110042049c00c87870f7a1f3c3a085d721862b3c15a49518252049c4b0898712b225444c0897f0c8610c499793912211261e4bc89ff0a8e27f24bcc4f5010e24924b0c9eb14aa258c52980870c8610c48f8494f89a650aa49bd0c7030643e23a0c7411339224617784d701fd1d2e0fe8347066217cc185811706461d2c177833d110a2234a1988af13222bc457289ed28551d2e52a8a631e6a294a3a0c5f31362))) (q (ReplayFast.packedGroup 6 0xcf21fbc88309ae0d641ae899b0a5a278418389bf11620fdc03c811712a926fe1778805106a3dd447c89be91070d641ae888293c30ac408b895513b7542c7ba499b822e2632211c087084525b64b6899b1521276644588a907910fd644385f307e9266e27a899b11262b0a4cdc99b0ee62b224cdc4d705de266a4e2c32f0a5925b60e6896d09b21dc4178831106be0d7427a88c39186223419e496d86b20d744b3896d0866220a4dcc2f1085626e20e6c1cd1377045c4ba49b98c8624624d8c88712f926b624a8a04934f601ca3148cb833e0f723ebc2b92b151f2e11096fe839b1f2c0e688930fad108e1ad835d09ea108c08547d795921f2c46587d7148e26ac3e588cb0fa62ada465c8cb152207343e5831f09ba147c27c89a7107e25140e681190f96291cbcd8a05156d269e75e8aa687eb22ac1fa48cb839a1f2c4d384dd0a3e13e408c88ca934f1f2c3e987d7134d22debcd863f116d269e27b877306be0d7426b88c51182221449f897d1359232e46584f70ee60d7c1ae8a4d12fa135cb4948cb89ee0c7c3b980bd09ae269a3e5cac30f9626c4553877109e202f456484d91196269c55e83170b02288a4d8c7cb136202f455349b189ee0c7c561877109b2269a3e5c7cb039a13e428f84db099a2b0c27a877106be0d7446284ad105624b442094f91446488c5648a9105fa5cbc754979101c65bbc9eb49a786be0d74256884102111f2e3e58ac2919b13c4c2e8487107623344c347cb89ea1f2c4d349adacaa295a4d3c771039a0d7c1ae84d905fa2314460882b110a24b441c972f1f161e04a7c86ab134e3ba452349a7813e269cbc88a191fbe28d24d3c0e301c20d4c86d47cb8ee20d7c1ae84d905fa1f2c27a89908f971f2c52348cb86be0d7427884871182232c4c3499d8c021c324cdc35f06ba264646288851dd12566ae9963291a31804b8448838c02220a343c4fb0f86147a0e6c687091e2a9c23e84f1130e2344420985d017a291c0e6979115911a1e2478991154e11f434384d915851a1e278898711a2210434389589323123c27a88cb08fa261c553498b865614b24c3c35f06b602f422c498190724bb24bfc2ff2a5909ae18286cd2d99075613581d492e7122cc2241f986261dcc0d282ed03f125a62488d2292c70884806495986ba0d7c460495385d60294b6c494f8c2a063a4a5c679120e59da49dc7bd09ba1d643a68795059205ea490c4dd0f3123ee3278fae91e303948704011864a0c0426f801090a70884c0c4813a1b6060496647eb911a22bc4429433062613a42688a6b1f451f867a285428e971f0c4d04741822e2e0a390c6011c691bbe0528d4c8cd308c4323d52f027d15f62c787430ba9004600888528a93004451c4547802229022a2c011149514fe00888fa8a6f0044409419580220652296c0110c8d0dfe008837e8027004400944c3802214b225ec011308112d600884c288f3004425e4407802212d21e7c01108f10e56008840686df00441e7436180220e521a6c01106dd0d26008834885cb004417242e380220b8a16fc01105bd0b4600882d08563004415841dd802223c20e6c01103b9063e008818e804b00440124151839a0542020c04115d10d1e32790d4868b137cbd942ad8aaa3aca00cc70725e9004600882110032269a094c48b29f9047686881872679006600880190d161a24755401980320044094811d055a1a349a241278d1a5e8a08ec019002204743418345024e060484084152245049e09391b9082a4c0a1a2c129024e4cb40228181220d0ab600c811d8252049c048d0bd01224cec0c0911a8123061c0c190ce80330ab400c801104261f4c4c3811a8033004415685f3041a024400c85152c5a0d1408e833f110a50ec1a693c90852004410281e913e104760088213041a0d1c4e24091824e0044156868d0252430c3428213042202444b981171d39024600882ad041a081408e87c10fb214dcc05833f13022214443888d286650fc457853f140e280c4a589fd137613ccbbe86450c965eacb2c83610c12102c34996bb11a624843fe809110f914fe29b833f110a50ccaf88ac68a6f00441098a4480330ab400c80110fb2040c23fc213023500661568011042611fc29b80190fc114de00882ad0d1a049c094847f067e2214a1d834d111a22bc8618685042608443e385372b020aca29bc011040a4bb450089f9127627f223fc0110d0a084c10289eb14ba14dc976851713c250ec53187b711ba1f1c38d8a5309a211fa29bc0110426083410289eb138a286c0d2808706365d04976434d80220814565434794ba182c51f434595c627643058a96855b00441568e330d063aaa156c127055a0d1420a91be868b04a41568415210a06048e742ad8252049c2a340118a8a14fc29b8129024e0044100820b0cc60d1c1a68345055a38cc3168e9f0cde151e44e8044868b0d341a385450a7e00441008663041e266c321904f20a60d121a6c35500210d1e008820f13620d343f58346869b004410789b1040227fc2a2853f0cc638cc751864f003e2bc21a3c011040227fc2a2853f0cc60d441a68347143e51a4578864f1f710ab60088301132100460088ab483d3570ca61412b850a0ab2008c0111489035630186688023035400881e900321524188854715c604ac17889fd067a50f43a045478a8e15264c5897f05e2) (q (ReplayFast.packedGroup 6 0x39e2534c4cf170909b60ac826c8a0f134427386430a0e623ca324a6381c2491a52fc48b17452976bfc8e5e92a305c44a84a5bad820d8252bc361310d294e2458362949b1ee48d98eb12f5a1bfe37f84069497190caac4a478c4a185c0c746bd8d7a50824a0d71112812916299944e9483156416d81ac947f1fd44694a3b89a21434a4388d8947307240e782e6946b0684518c74f04bd28b63008603193528a62e78764944713ccbbe4a1f86260c346df4a1b8aae1afe35f8915118d2866af88e66942f0dbc75849839306578a0b5c16b16f11abe0b586ae824305ac0904a1582d62a723f8c16b0fe100260b580088ff305ac3fc47e982d61fa2469c16b11a5283e0b595ea918f05ac46347f582d61fd23f7c16b0fdd20ce41995f0941b0c441878b3a940f281c5d14a09a5da3472503d2ed1a3d280e0528d649403136c4ffc4950d0d17062e081730b411e7e325879f0b0e10824fec6371d81035617d80d48ab3536c2ac49fb84423c6a4fcc5ad0cf527d646b94492ed51c1638289a093e313d440049d1860e14b24d8c60b1d7d2006321808725da20044794983801e11121afc3050be61e1c1af497b862650b47c949758c9e5df24b6c31305da50b4af84955861e53ca466c5950eea57547c781ad1d5a0884bc048b3886218fcc1f4899886229d203ec04f00fa12b6416943f09591fae18d8431010e2262387c311304a4bb2256c16b05fa1364b9781011f9e023401895ae88af0bc4ac1883311f10d7e130812f2f310d763f5982e86b74e7479e42c38b5610bca1242bd86ea5ab20b5c16b057a25ec4e842bd8586291c4e884d305790d66068891082d725b40b589d109a60d64383939f25ea1f0431b88b3156d0d661ae816b06620b0c4e884d306be0d6c1ac898311ba237c464882d1f16283c5238aa72842139422b8a2308b21b7c14f80b32c150d764e884d306ba0d7c442816b111a22bc1ac939f0f722b0c3b88fc886b327444c18ecd154d05ae0b58974858705ac08a897482d7274426984eb06b225b44aa88cd0a161dc416188dd11be4c4ca1d882d016605ac52f80bd1f1653e456c8a1714621c6c1d2416b866a040c0b5811a86b30d6408184ad02d6046c3df8ac886b31c3c4e884eb020612b4269816b06b625544668359204e40041e5811b093e28ac5644955820605ac4aa811a92db12b45644955895a27444b6897a8e1f27444c189d109a623341619431154d12b64e884e909a60d7c1ae87732ae625ec4e884d306be0d743b984e92ae612b441a8f8b1362255418f831912ea260c5078a2301a21c3c1d2495593a2134c4f88955156d27c610989b1948e27441af835d2d7626c2256c9d109a60d7c1ae877309d212b24f5c39d1221279638496650972278c06e86dd0caa194417196e7031d278e11396ec93c31dd4b7b8ead060a1b3425884af0c3618442db836105a61aa43d7865505c51c063858701031d276603c89e293a305ac55749bf920657524dec30d2fe526ee19587130f6d26a621f95a69337090c0eb49178ca2245a4c9cee9110a50ecaf049919d621a1497a498d8c860c6cb3d49678a02259a4c3d45d137905160a290c2916710c4459498389022a9a0cac7a9032925ee2458abc92db12045648a2b154d258e3018ada916750ac459896291eb195447a496785ca044a15ec4e70579258e1ad835d09ce1082466c35f06ba13acab948c38caa0a0a45bceb108d211bc9e142bd86be0d7428588b711ba0af4462435986b20d7c1ae8fe32ae522de1af835d29fa0b0cab948a98a060042441c7590ebe1e52211c42307960f348884423a1ee0f4487c43f7853e258a1fac15904e505ae08c816b148d0f26b3b84152e2507361f0818e82d70fdc08b8975039a12340b582ef0622073419d888b11522adc1ac835b0b5610bc1e4416b85de13d4188816b1592322c3e3842307ea488ca598a22884723340e643f586225c1c4fd416b89ea0c440e6835906b6145c461943b2866042c08496771e5602cc31b84150dbe1ba44be888b11520f242d889f502d6288a0e6cabd022e108c1fa868703990fd61fa896c884711f4248888312e9073656483f51522108c0e684db137629c44418969116e2ada211c11707ea07344b6842312ce12144bd8969116e260a4b6c4db1521108e4c381cd08fa108c27c851f0f9e25a457688b71509108e27b847d0f360fd40e6896d05de261c4c88a05084626324c8cad9090a2a124c3c4f709b2261a1a6c6c5069922de21788b68847121456e842315a5263653f942f151125b653484851529108e217842292b71f3c75248b789e6108e1ad835d116d0fd61fa8ab7022e25b427d87c72d1e256c1fb89f512ea109c211498989ae27da4c3c2f106ba0d7c3b9899092db045c1fa8ab7159225d427b877306be0d7426b88c510563dd410689d092b70c3c188895a92bf0dec1bc800b30a125661bc95cd0ae21e42461c88512f9220e4418aa682d705ac4d443f587ea0fde0e68a7087eb0fd408183e912da10cc28e84f507ed220e278898729ce61721fbc3f505de135c188835f06ba406446143f5839a0fdc1fa84d7039a0d641ad8883022e26344c98967062627dc4af87f7131216ac24689d912f925563b9835f06ba13cc4ac43f587ea07341fbc433022e259a1fac2ef09ae0d641ae888307ee0b241858331131a13743de949107ea) (ReplayFast.packedGroup 6 0x133c98d425388ee5baa120c2530481296e3dc8a5a956b0c0c55a489989ce22624bfc32112fd065e0c3819695930c4456449e18f722782461c7c11185278e38189e293cb1eec4f2437f864e0dfa2dbc7b90b6d239618888e494a70eac77649ef971a294c5c84923861e0c4459b487d861e0c445a0479f861e0c4c1888b448e170c3c1888b3e8a130c346d8421d9d42142410e842d1c19151e44289228a1f021cb54440b8f76245c205421d843a555a094c4d30251102e1828ea305a212c43c9861b05c614dcad3421d8a1e3a842a385090e161e7c273843109a60bbc7758acb0ee2139c771844713ee3b844f78d0d199a08343e58c4d19aa3f6c60398651f465df437d8885110e155c0df85fd0816192c05088791182087443e4ee189ce25d47204acb85de342c4ba8e5c8f3f10c455e8e3a8e173a842a38acb0a1e3a842a3850909ce1e7c218870b1dc11e7e187830d0f3d1c2e26984e705de04a472c8359041a36a464f8fa330ca18242fe807500e234243b89513110a069442f8879043a086c09095e9082a0792287cea10a8e14242878abb1dc6124c2188eef0f9a173438584d313ee355a777c4e715763bae72b8d070c9e0bbcbbe450f9d42151c284843109ce3b842878acb95963b8e18783131a192b2e2738acb09a63b8c3278d009dc73b3c71e4acb85de134c56594fc8a1f2de42874ee18a22341c2458edd861e2b562698ad490072ccc5b7880316e53b6e18d808709165aa276bc1a500e217f443481e5043a0482769c1211da3079420a81e29d9f122cb1b4ea3860a0b443ca4ea188521422385c6cd2e5a3ab43b1870b05c5151e28484291ba9143e55d87bb24460cc448b85470c363b2c1578eb10a1e4dea703c4310852376a6dfcf7519113046175977c87cf06bc0d883e6959b3e2c5a345098a12555a4f4c2610be63f0a4cdcc8913be378247dc2110555234e7ba8f8b18b9142628484e709a6610c286479f86b23352326cd192f36344a1a1ceb10e221c5c8d98331157603cc183820d148e1e4c5b185ef0686266cb15450f88d22442284c5090a1e19342739809088e339c4f48cf307be1dc417e8f6119de2af467a931b11ba237ca199497118a20b4a1f879f2e5e4b2cb8480a10d2a155c2fd887d90fa234a326c5090a1e37543959809088e193447d887f8ee20f7c273931b11ba237c416943f2e124b2cb978f8b118a181c34a80a110fd23ee47d8e0a8c9b139c55e931b11be50fc6f388d11bd51426287980909ce14246738a3d1bbe3774aa1850d091634fc46e88df11c66274a19885f105a50fc48586ab0d661ab4af88ea92e5e5c246f0809f014602842f983591b0e0c545668c7b034a01c42fe812103c60794042864d147d2b36106989f1bb63c645fb450989ce143c2848cf305fa36fc7b0820d19dd14262878447159a14242458e071e263212284c3df09ce602428488dd11be525c416943f302e5f7c7ba810101fe321c4e1807700e602843b887832ae61e042fd86070d5a21ec46380090c9a02146084acd89ce143cc048acd0a1e602410684e70a0a1f9c98d88df287e3a842458e0711a23802287cdd519d2143c751820d0f9a2aec6f68773063a3ce463e8d8905f23e7c0d28f750be620ac756887904323502751c50f1576133c6f3853d1bd92b3698d88dd286657c46f6450f99d22b342878e09099e23ea287c50f159a122c26784e70a12237446f9433105a3dd4af8820d1911143e56684cf0a1e380429e8e088a1f2b3433285050fca122c28788dd28664fa4af886431c092b365668ea29d970c143688792959b5ff426784e70a12237c4168f8b1eea31f43dd8acd1a813a867588ea112213a8e6f38de9099e139c98d86431d46133c75cc4e726363aae46f882d1eea31f2751c8e31216081c33c85ad17f123ee18e88fa9d4311a49eb4e9f85da544a74ecedd2be138ce6618601199136fe6258ce709ce28ea6ced72d0d9e063a1f2c3e530a53536280838f08d611bc26592f50bda198a691d7870bad1d1e3a3875f08e9347627f92231aa511deadc80b1050211da2c4c38f0b86162267ec6411e51326e2aa88ec8b131c2c2d041d58b120752531ca6325153046273962896f3122c71e406f80de0a2c0eb4b638cca3e3cb4d4b3b8e361ec257cc48b18512bde27f958095e30f6c1ea85672a2d177e29985de95db1c540c7443f887e1c5451945b3896212bc2d94ae9808a43640c0930e9027204c9884ae3a702438c0c2931895bb494488180e125352b6e2588ab72c3e11c21ddc3c70776439a510ca2128552b4e3668ad320252b6627f968e95af0c0ca2c4ad3af265402566d2c1122e23d41684a8f86f215c45474acb8916396a564c313061a2d8a2c3c4df098515ae2c3856a958f101c2a24ac389fe1ee4b3246e18f821b84a2b8470957b1f049cf4abb8f724e7a07ac0f52ed92a1685b85672185150627594428a7714ec542956c8a7714ec2a0956c81a74414884866d220d032e06980cb00491f2e14f87ca956f12c4acf4ab585b63efa557c221053118663138619031d29d653a8024954f461c8fd933922324beca0081811f352a761218a1c848300041204a97b12a373a54ad6a506e23e249c74a9386260c74c3d42a9819e0b94154806e9523170c2e4818e9513122470f4a85845658aa53fd6c3154129d615494ba94e310fc3544a6b8916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120428588e1104e237c4168acd18be0d6c0528cca957f3a8426788df105a082c4e1cf8b1a85214e47087ff11c6242c2d694652d6e5fd213bc85304ee08744e18e668c0f088419480f3143a06bc181962b0c0d270e26784e509022afa4d9c82d1e11266e05088cf8fe6231a429c27709d2214c4be487f98a2277c6904853911a22bc23b480385d604c4bcc82c504650fde36683f68ddb0fc483446bf8dee233a29ecf7518a10d6e24097b084ef09dc29e835b1bd9181e14f86cd2c465e4c1a484b52c150d6e10e81150402133cc31835b0902142c46f882d0c0e10d41058b4518be2cba303cbb318be34c21add8631d0e0d6c1058cb48a7b09dc10e86ed0a7a133c27484810a16237c41688dd292e50cc7ba86070d7e07f46414607899e13a4240850b11be2374a4b94330c0e1afe21a86be8c0f13a43038cee8a7b13a42678df1086a14f41ad8ceb03fa31fa376c1150dda080426784e90902142c46f85fb100610d41058b18900720b41058c5a8ddb133c73084350a7a080468746bf8ee60f7c31f89b328d9195e7c58b4e8c0f133c2148e9c84ef081413b45fb863e50c213bc803043a341c13b81150c0e37dc3fe88df105a17ea303cd07022a133c30387fd0902237446f9433105a3c347ba820d18d6312c469983d053e0c1411086df15a6195a303cd07022a378a13bc21d1a0e09dc63987fd11be20b408a85fb841a36fa13bc21d1006341c13b85fb0ffa2374a198f0d022a57c466945fb843a200c43f8d0684ef133c08a82771bee382c3fe82fd1336237c416943f1f165cbc3c08d4b013e1aac14f885284ef045439584cf10fe1ff424088df105a50fc7c58f75041a321cbef89c3189609dc3c0983d0bf6181c37686f30d7d21fe08a872b099e21fc6fa4d078a0a11fa636c76b05260a442e785bf2bdd200e267821d10060454b58949d0a162374a198c6d1bda0454683971b19d1341e08a95f119d531b6267821d10060454b58949d0a162374a198cf12be23822401d863099e31b4245850b11be20b47ba88031a0e084c67a8c5f16e5341e1098df6900731b468397590dce084c4014d07841a084c63f4c6d98da341c3fe88dd28760d941098b6e9a0f084c6f94c73822a37da636cbb71a6a3a2462fc31b28612b3e31f966891fb0c44a5942a1b01262846c3421d843a341c62f8e5518e60a846af88fd159e390247ecf3903fa38ec47e830d1b5622646364d5f98be134c72a82a1116638ea560c2ef09a613ac1888ac129f9317e1508c5f1ba931d67c58d3e98e7134c1508c5f1a0e395479c8dd505de0cfc44688af2856394c284828e93df27bc5b347d18fa252b2562cac5290e1c9a4decf8b169525ce7c58d5e9063181478242a188520a821a0c6051c050a8672a82a11a0e133c10e8f39106225cc55d81fd05de26f447c888d115e0d024dec9bd09ce28eca448dc4937b31dc63984e71c5925ce4188d071d3222b479c897318ea139ca388476915b139c9ce84769063341c10e8115099e07f475c42a19a0e087479c8e55106207f415084350a125fcc65342a1843a341c41881fd1e7226f426782a0906310a410e8d071caa07f408a84cf1e1638146448dbf0c0a0d6c03c88ad10613c2e10e8d071caa07f426784e90a1a237c4168f75099e045479c84e90a1a237c416986711ba50ccbce8c82937b32b44de8db69e13237c7504f07861a6192150c4e905421432782c2ed2fe60b040e34eff9652182c5d84ef986265daa776c3272a593a660fe821c9cab081410e4d0798be555a560c2ef15823ba2633cbb106b62cb2573cf8b1eea2c6a254c48b13be12a4594843515ce2342254d54305fa277c24584cf09d62b14c508f6111be319c2548c72999b277c17e8f61197d317e100821c81ab190c06a435182b24c541a89344989b0c54b3e4b3b834a0c6c1ef86432ce129a646e88df287620b4a7c8eec8db3182c74c41c79eea01e40e345119f16317a122c5fd0241087677c86d9043a29a41228d071a1a139c2188a2b1a12623446e88df287650fc2888cd5022a53e459b45119456342468398810e362bdc6859685113233346268207167509165348ef90db2087412284cd09a2144408a84a1099a129421886430c262e442a4980c8a2339542a48e56848b29a477c86d9043a09145158e5728562374a1d92ed1dfd091610e86d91df21444782811514d23be436c821d171a2e3c7848b9109160912782c115171622641058b208a230c6c04385412d52122c2884a699df21b6410e8a691a0e60cc7a38f0494d308747838517022a29a2783c6d91df2193c18e821d0a2e3c1c7d74f0988622e2a783c431022a2e2a782c115166d3c067c58ccc9dff04545c845b3871e16ca654c48b195122b645695e49dfb122c68a4efb976223645944ef984260872597cb19165d2cee192829b1676582c77ac5992bdd3bbe300860516593bb67ba8c489dd7122467b4ee389123862597cf75165d2c6626784e90a1a237c4168c5b0a7a0d6c58c4c5b9eea2ca25a2cd31168a316c275835a8db310a410e86d9069e4dc2770cf471a693a862738476959718fc5a246d986aa0872122c4ff0f7e0c943d993d708d2084c27f87bf064a1ecc3888549096e4b742ca8a2b06021dd45b195d50a6217bcc5186d905ce091411f88ee8b830e4c2e049d5830227520a8c56f02a12b062698ac088ef) (ReplayFast.packedGroup 6 0x14421c4cdd715822e1a167c4d30292087416784cf11be20b44de8c5f04023c02167c4d3059e35620fdc4d3043a05240f881fb1c6e133c47488050cae1b9c1c4885511be50fc378984308ef376c3938c7a8713195c269821d029207c40fd8e3709ca5e9c1c48e5915ea377a1c4c6e703e2195c269821d029207ec71b84cf11d2201446f88dd11921394378838915ea5e9c64f8e9f040a34221c4c1f10de250fc96597090aae20b4754972f0142028cbd3848109ca052451e8ddd0d5a31ec03883878bfa0e1c4c889110dbe11da1c3c387071228fa378c221157e0c0c56646e789a608740a481fb1c6e133c46f882d1f1623a4402833f1a7d1a7657a89728caf07ecaab45fb971e61746ef45119a7e61744de42038e124bd47738599044203cc1958777035907ee08a84d3043a052471b81fb04420a6c17f84cf11be052478d8b8f18be080468541fb89a608740a48e37099e237ca1f882d137a317c78082030bf63e2c6b0872703f614422fdc4d31f1635721fbc115170d0b3e221882d0426237ca158e44800f1bc437c800683e307c40a48e4083e3195c3d881f10292087443982cf1b4e214c6c342cf890213a418c86f70d3a128c75a41f190fe1b9c24087b1059e195c0a481f106520fdc1828221053e37542698ad3207a3c7a1fbc14909a6133c46e88df11d250cc416880518ea5ee418996331ab907c645683f7013e134c2fd84cf03e22d9a456c4d30bf62d9c54c8b4a8dcf1ec432b8149115a134c26788dd286638f4373946c915b376c77b8e5290ff1ec432b8149043a21ce7228dd710a7134c45947b1822a195c0a486dd0f62134c2fd84cf11ba50cc2a18201166d1ec65c584d30bf50b3e269821d0292195c3d88853099e2374a198f0d11d2201446f848110e621541678d8706ba369a42ac33f1bbd0b3ea1f882d01e60b3c2a1872706ba31d46738c7b04422154181800115990b3e1678dda90e704543d848539c8a392408a835d1bad1f5e32096608f63134c32b81490dba17ec2678b8b171e237446f9433105a50fc7868543137a235c5ad8b371642080418186a513dd1b760a4821d1c6d1afe1aa928a8d3b3c3406086be8caf08740a486571c6e12041b18e408caf195c0a481151ba9195e32b814909a61a745c246a5853e27ea34ec4cf11ba50ec1b28c5f1bc2080c6864657843a05241098dd68ac31b747738ef50ac114ee0529766856f46cc32896531d620cc407987770d3a1a9496082e7056e06e229ad52b04bd14ae18286cd1d5a0a7c110861b0c225d741a48a28801f003c29d44cf89ca21ca23bc0b308b90d6e18687d711f105261ad8148886b0c0c7f34429861e620a1adc4e7308611da15bc015122109de7c786630b321ec20a4c149043a09dc15b84cf09ca1204755850a856f22b463f4277822a09dc1ad8149043a10a415b87bf099e1204272850b11be20b428282130a56316c21a93d709325bdc75684af0be6535431b85348a57141424084cf09ca142c05e8c5f0f7e12a4956849904d6080453444a985fe03644ca82210536083cbca42b784ee084c31884cf0902139428588df105a12a43e28201056e316c777843527cd12a6272852b18ce12a4666452b84020ade2679431056e317c24084e50a16237c416852b1ec23dd462c442986b6052413b86570f7e08741098429054a398421a9370885309dc32b87bf043a1414bfc849908524f5a32bc21d09ce11dc46e88df287620b432b92ed040221fa32bcf75164914f6c548e728a57133c27284810a16237ca1f8efb18be10a46978a3b18a90d6e0a484cf043a0d6c08a852b12ad0d6e282835b023514ae27284810a16237c41688d286b7052410e835b099e1204272850b11be20b47ba8ae71f16317c1008c4686b7133c273847711be0d6c41682010a790d6e46e88df287620b432b426d862a09b20a4c35b1366082c13b84cf043a555c198820d029216dc6f184e50902142c46f88e1287e209c42980c103fa081c48689c301de2cbc5a28eb10a562b8a5b8c1c913cd2d1670393650eb64c3c0c29366965f0cc40798a650c2e3ac458cc52b0045185e3af875d217116de18187770f721b3475696c10c2e16da4e1cc0311a22ffa429cd8d11a236420a4c20d04ee555c28183310606133c10e8505293a07f4103890d0566214c272850b11ba238458c8871104e1ffc060891101b605245e68c01062a2bec59780ec8293081c076809f0292270c86141498292074424c838112c9214e6f88df317f610d4429988c965f562c04f86ab1f752c666c68d8f165e2fa24e1d0d31a4526ce10e820b099e255c27284810a16237c41684431a81195e976865686b709dc3bb850506b608844d98201076e046a4d9c20b06b608746f184cf090213942858221060609dc195820d138609ac58c80f30a0658ac4d98de71bd22fe4597c43510a526ce110832b053a26ca58cc4cf16d2317c67449c3841a133c24084e50a16237ca1f82210606270c55f8deb159b50fc41696e89387133c4e188d119de317c5b64abf8eee0c0c7f381af028e12d448849c399e6317c5b849b39f0e0b4438c816d29890d6e0fe835a92af133c4d989c286b709dc10e835b12ae0d6c08a8d41099e139424093510a15255e28184cf022a350c4e188351272255cb2f96651bea1f04bdb8df092af5274214895686b7133c55f820b09ca)) (q (ReplayFast.packedGroup 6 0x22243ff8827110e216c442887109be53ac6d78d111cbe06941af8afb10431aacc2740fb816e0bbc6b394eb066e221c05280fb0fe308646d7443b8aba38e21afd5a92b16027c10b835e816f0bbca2f855d1c7210ec252832901e6140c05b830504424ae4ae284ab0c4618e60f780128957137cc2785870da2197400940b79e72397c52681031ace39ac55580b6887710ec17784a5a85e39ba21dd45f0a06157471c82ef08761514182877509be140c07992b92a46132c48880d1018e111221dd65f08760c3c6938cd1067e22241ac88271a3611662439771269d10ee79c965f066e2224413888b12162214464885f110e09942528a1319a235e46b781a5090e13b43218a4b010207940428911016603b405180a10fde1fd4428863908b212ac21d821f10d118e6321840f28ca5112252d65f066e22244138e5f2ee24d3c212c4871cd508dea178e508467029410c80fa81e30294c418219108102fe0988b0e816f0cfc4448827110e21b444294972f8e129c25084a5123601d403880a503b2121c9a780f1016602fc05b87e90ff21fc440488210112214c15f8237046618e40988425085e01a2429c33f110e0c9c19a80fb058a085c42986df25f9214e19f88890ffe2214a4b888704d6249c31c8424908303ec443480f860a625c4e548078672544c3ebc3131a55169ebcc86750b4e04fa2a2d2b51375057e0af86150c462b1c29b81bd8d9226a20afc4df309e3fac2c386d10cba151207dc86d105a03fc07d8233046e129c0e081bd02bd1e6631184c28a730dbc3c84479865e1ee4bd6853908f20b2c3cc84070f6322940c747998f721b14a6e45398a72197452b471994ee34421b7c6150c460dba34ec6230b0d1a5626b89d88abb15744ed8cb68abb20c4652453b85de577a0cac1950f6514ae17595c30a75102e3e6852a87131eec47a840a81bb245c3dd838901ba1c6434e43f985e225ea15dc5ad13f2105433a41ab862652820d4c7872eb9056e4f88cec821b2ea428b8d248127190c21583df0c0213543b884f5063623cc9c288b511720aec0d481ab115650fc460884110ce0fe4b1f975f021a079c01a855d0d2a024c0ad815d147d1c9619597c08e2710acb1f470598ca1b0466846af905a224231ec32b298a582c77a87b68c7318f431c86ae8df335e45f2858b8b5a162a378c25f0f0e5b4229dcee906760c3c59e4125a1a614ec2eb41238246049443c46e78c7e0ffa36ec64107fd14b6182852c8d8310ac27a8b3a8d7b0a7c19946698f8e195438245fb80f25d0c7ba4473861e08642398e9e893b135c30280791eea4d0c1fc4343866246cc75880f32e6a12741a188cc8beb135cc1c458b8cea0fc4a3245658dd21af229dc3070c4a15943cc44a389ae1bea23bd399279a0ef4882445d8aaa35540198a2688b70114884818727b50fde1ee859107a90fd618e87d686b71f0cb4f43518e0e1d2a15bc4ef12f509ceb6383f483f73ac415b872483e314ec7c5414980b20b3c00381f102921b740fd82732dee133426788e9100a50846ea427383f61b7402c80070efa0b3c116814904e50a86251880684e7030424084e50ffa237447088e910e2232441387ff100a50846ee86eb15f656a422e97f508b609cc07780a3009a06142a883b3087601a43608915101d07ee36e805903f605241ad4059822a134c0fd8149043a368471b848131422e12003c6dd09a60d4402c81fb0292133c46e88e92876201415083f7000e50846ef40078182133c474880511be50fc41688dd10e2217c39582cf045a07c40a48fdb147a3aa4b9797092596027c05185570b16376c23b86030bea07f41038ce717ee001c1fa458b9d823b241e7820d0c6e339cb658c7b189a2fda1fbc14903f60d4436e835b89a6133c4748805067e361a150c481054214fc2fd94271fb62d6a1a8c059059e07ec0f88149043a0c9415287c5022a082c06c8213041e0804b8783510a7e4a2a1a8c6311c92368c60c8e451a0628b41a8405983f6052410e83f70b161b9c06084d3099e23a440288e10ffe209c46f943f11ba2324438848109ca03b4077802b0cd22bec1ad86eb1bbe28f422e97f504e65c2435686b300b119a63348ddc8dcf05240fd84d307ee08742c584e51b0e2bd46d4458b9b46391c6eb848b061a139c56a43f7822a134c10e814903f60fdc26788e10ffe209c46f943f105a237446488710902139429f86e7314225ac5c78b8d05fa5cbc3c097090dd6028c35686b304e61174bfa80ef00b3162c02c83b3030a01a4975880b0bea283a373c4d316b6317c1008cd487ef368c723848b31420fda167c1fb0292087416781150dce120427286d31a7619a469f46e79b46134c6ac8a491bad19a61868ad48caf157c334453f818202f45ad42a185422d9a1c4c7bb122e3a8c297838884d70bac54087370ce6057a0fdc1f1029208740fd826b0a7e38dc3fe88e9100a0cfc32b8dd48d3b1c4c1b782e31d95195e3bb83051fce1efc4a6829b1d6217bc38c836f05a23b2c2b78db88a7f07ec0f8826b2cbe052410e853f2cbe134c32b84e5099e237c416869d18e9195e6ac8e4709ce3cb229fc1f10292087428287bf16f21264055925f0a2302946ab426b83f61414167811b03e209ac0a4821d0a0a1efc14d8b7909324dea1c4c6550a7d0b3e0a4821d09a60b3c1c484cf11ba237ca1d882d1f16) (q (ReplayFast.packedGroup 6 0x36c1a58a8f00850d2e33285888647056408986650a020aa44da9421110a21c413680c101c6017c91a42a9a66e49e4060805e81fb027c076c0ed1bc9026e05b820d013608640ed832305660d2c6d780fd05524c6428091512d0e05d402d847b0016438c04b8a62869703ec05b834303b50c8e07d809b016e5cd40ed80f3060e0884194962b142e3ce46f2835f1cdd026e05b820d01350aa639186c309320bac9bc40fd9a2236bc0ac8c2481db0cfc44386af1c71026e0ed87e50136243410c82b30a060c8c05b80f301f603f43c4812501da072454e40fd8fca076c488832301e603ec05b830701fa051ca0b81d10392613c50e84b3044601bc154805d09320bac4b2936507aa392c2178e0e81fb076c3f28503064602dc07d830704b6097c55a878b024a03b68618c2481371f940ed89110a06086405b80f301f60c1c3ba8fe7157e03440e582eb01da1dd43c483e7013503b611080b3309e098412d84cd013e0a1407692f5104a20a44138637105a242c444833f1bb237ec6fc8bfd0b1603f210cc207016d076e05b820b0235065637d8e6e82c312dc25f8195069503ee05b820b016e07f407d410d9a7a26246d240fb9bca359c05b820d03b603eca7580b72afa0d641c68161021a08621c6c7b9060e1dd419885031d62296c0d897e883b7076c10680b685d7109452e41db81f653ac18c957d06b20baca898885055e02ac05292470fca243491680ab014a3c8c17594eb2332076c3f8887881f702dc10680fa86b326245c441fb85d643ba07dc1fb01f60e346fc8ced1a8a37645b584d7014a190418e877330fe20aca19949709e60f7c21584210f4e23142288358871b07ec18989ab04310436175942e81f703ec0fd8103021a13dc333863f1822334218cc5a71a09086672589891aed07ee0fd8219063237fcb2f8b6a86330584b2f8b9482c339446be81611a5508660fd8de506220864561831930ba50ec44298831acd08666958e8f13e239420fdc38d03f637fc6fd8d451bb22dac10c83599e7237ba10cc4d7090e5dc40f841fb83f60e3410c8e511ab62e2419f8889104e0d6422c8e428433086466884d72f8d086605b81611aee190c10c833f1116242c10386f8871b0e3407dc0fb1bf10e36188852b071a169e4c48cd08a57040c6ad852b1a090e361c689f11aed0e36081852a863313d468d8e7d1002390a10ccd5b19a20c3c4e741fb9c9a35e46938161861e262205bcca5016e07ecc448de502c207ec26f80b70c3e625c1c6831905da0c4c19d8e6b043236ba1c6c0b703f662246f28319016e05840fd84df0c3e625c1c68f3906bf0d7c735438d816e07ecc44811a86bf3bdc72f4319816e058418281fb145e39ba0fdcca5016e084c71c835f03f60e3418c97f31bc90e3605b87cd02c23ab42f9840b1b163afc1c6435f816e07ec0b089e11cdd07ee05b821306be02dc0b0811b01ba37fc6ec8dfb03f6362c18c86e92dbe3dd20fdc11b1e720d7c05b811b02c2376406e8dff1bde37ec7ba882b28665c6c3eb40dd8f7603740fd435f8b4e0c4c1af97f31c990d7e32a85a706260bb419d821906bd19562d3811b1cd63ce440145a782c21c6408d80b70dae07ec6e185a683f70c148d983890caa07ea36bc161016e03747288f75105a221c74f86d68e331e4418980b712da081438c480386260bb419d8885110e50cc41696311eea390a3c8c0b70f761e4418786d68faf081467647918f76169a38cd7f31a091b5e1028d2a8b4f5fcc728436189be1f3430f87910d8a59b416497ad122e0d84b9f818e8abb3d2420144a5834a071e17c81c6858f5abc164962d080607743d94161816e084c65281611acd08663748a1082c312940b080b7040a362c10c80b719da069418a82c7026208445fe44a582c203c46d7438d840a336a1afd7f31b4908e606c928a82c302dc10980b7040a3794652838d06be359c05b89e502c2620c74f87d682c30bbc05b87cd110e21b40b084df0c3e1e4405286ab047204c46124483814a200a0b0c161110d0e361c6811b06be0ad419480b7090630ec6958cbd1afa04c418780a52fe63944bd7861f2c5a100c90f86d70225120e19489910a0627ac4cf87bb244612648eb83db2dfa4d9420793588877021c5eb4199814a0664076438d9cd60c4c177833b110a50cc1c695f118a50e36189833b110a50ccb18811b12da3ce468d435f842202da161c31d126502de05b8e6885432f9410c8bf0846f240ca9e4233ad5a01741ea415b8906574205bc15b022a02da0ccc1f10542208a0b0c82d1eea38e20adcca5172a02dc1008718816f02dc6f240fb82b63762078c30d05da03c205bce69194a0bbc05b84a481d30bbc11b40b7a8be03a405b82ef0aba38e40b0833f110a221c444887110b6209c3ff8daf08f239ac182968902be137c72f8afb01f620820b0c161061a36ba0b0c337110e36bc1198d6681f70c34ac582c506bd03a617784a50876137ca2f80b705de03ecb7b88411cd6137c1168775122202cca758447066e2224413888b1216221c42d882d110a217c0798daf1a222aac0d2864314960b0c0f28c4d0102021470b8161184a353407480a301421fbc3fa880b1142212c034838d0b4e419487a90d7038219cc0cf8199217503a6b6c80ff01d201d4ae084a7101621e410d87ee90830bbc26f96f7060a5a2473594eb066e) (ReplayFast.packedGroup 6 0xf64087410da1be4da41758a0b0ba64dd41e1817481fb03ec037800f041e005c103814703fe053448880fd121a05b40be8eb10fce4bd44868503066203cc3bb956d0bde0c2414340fd802e5e2c0bf81a11e92437c9be916926d24c549a9855307de160a007c0fb022a053407d806f1222140c1988017032a07f407e822b21a657bc1548343001e0344066810d1d2615a457285d714165ab2086c3310c761f9c3a1891f05220b2c0eb400f802e03ec037822b068624440ca82a903fa140c19890d32bde03f40a680f30eee0d2c75887e70eb604340e7800f02a5043600b958f10265c5405594eb063204340ac971901ce48b21a5c0fb029a244419880f30eee0a243d48a390c750d0e8d992f50e861f9a154c33101e61ddc0e981cb0ac60b9c31582890bce4bd2115c01701f601bc0ca81fd01fa244411580cd055205f449892f4855303ec488806f029a065400b81fd01fa08ac06680d1066203cc3bb90c31d2628e414492f5117e3fec1eb810e845707f448880b31a2236bc6f28d6702b2299a0cac0fb00de053448880170c625e2c10a81df032a4494ac78c39178a2ff45378c3483bf07ccb95414d81f601bc488833101e61ddc00b814d03fa082c103972901fa0ad4155970b01a20334140827b0ebe1d7451c90b9117e0f6c0878067090a0d7c2138e42829b053407d806f122204541a581ff033e005cb9483431d621f9c3af82a31d621f9cbc58503066203cc3bb92b505520f6c2cb805d2ada527c2f7884d0456077a1a1c0172f165f743a6839d06850d2e07d806f12220cc40798777002e5ca410a81ef05560c24a69414d81f601bc488833101e61ddc00b81470c62074c0e5820b05ce09ec155406f81f6049c2108991040a0844109820d12220f9c032801700de0d2c1448065066203cc3bb80172186053c0a68531001a0a860dc81df86120b9a037c3af18722f145fe8bd700de1dc417d81a5061e1f04b858ec1054218dc4f5936926ba103c0ef44218cfe1a2c8d943e781f624444c8821104260a14155434b98722f143058c1a81f7046c105820f06960f9c1098201224a005cbc5863101f64b421a5c3e7002e046c109820b2f1618c41078201069603ec968814f029a14bc0058179075d0f9e1a7811a81f70d2c08f886f07ce04c405f8cbb193a314c07d809287cf356c3828b5086972f1460d8b0f17ae1b0461a40fd869603f21ddc3e7077611da1f3c3b507820f0c87543df833e0ad21ecd0df26d20eb49ae43afa6fa437c0c29314871b35ec3008d7686bf4414c0983af21e90d66c389102869730e460d860118690d0e1ed82a98552043a0cad78b21be4da48b4937d032a4c547a4818526a60fbc60d4195a186065461c8bc5183630d426a8962817f02fc5934195990237646a28bfd02620652191d52730c10bae3f3938685530aa4213842f1c950aa688393d9078e4f3a10ccced1bfa0694711406f978a01bc60d41dd9af631946ad8cd1136235120edd071081e42d20cac195008901be61c860b00dd065685e83f12296454c0c2905e82eb38a46488d511b3233e46e6877108e5051e10382110c6104966ec842b1bf1043e7148cf91c4a383c4dc8dcc81fb30e45fe8c1b17ae0c3c71a40fb964e021c62940b7881e4b22037cc3917fa2f945eb8c37061e3d5a00bc0b7041601bc05b80170c5207f426f8ea51eba08343f2880f0cca5d242248753015603b69bb924501ce4382037c0b7002e18a40378ea50f76137c08d83310a061ee41038125122203cc7ae83e90376100c20283e3013602a4159824f2c2a12d4068837509320bac35190b923ee4fb497b8eb7230102a6b688b711539026e04a952a80df046c05b80171d4a1eec26f87b90c5207f47ae8403080a0f84b57866303ba4bd200bc0b703fa076c08a806f016e076c07d809b0c0e086400b8daf1a2230940ac94ad095e3ab43668607045a0c1c0e8826101fa0b4c076406f843202dc07d81db0136181c00b979702ea027c0548daf1d5a1b341168d1100de056407ec1d10e5606ec3be934922c24b1c2af80330282212448a86bb0d262c649a540edab6a05d2054d6db068501be5fe8c1b094630ea00bc0b703b6086407d809b0c0e1ee46888c251b5e1b3418380ed312e12bc26680fd028e0724a0b801700de1d7c3ae80a922a20f641d18e16815302dc18380fb03b6026c36680ed312e12bc07e81470432181c6888daf0f7230940e49417099a005c03780f314ca1d743af8159021e0f74054834b12ca432c0338e0e815348c490680e5211501be07d9897096612bc0ac81db016e0c1c80982d3022601bc02e805b261a47042079802802f505c6888daf184a056404f80a9049a005c0ba9315261645641f981951bb1051e0a395012991051eb37811281fb026c07d80ed312e133405b87b90d9a0c1c0a381d705b6098404f81951bc903b605b81db043203ec04d86070f7234446128daf2db61b3418385f30c4a074407e86f104c21d7c3ae821705a608945238323070203b48a8817500b60f6408984e3074638947158e0f08563eda076c0b703a203ec07e86f103b6086404d86070f72344461286170d9a0c1c13082171b5e5b6c3af82d30c4a0894523832307020aa4059826d10ea22240ac80ed2842039c6ec90c520c20fbc86442a982b25d4433282a901da0d2e07180e721390c8e00581750646)))) (q (q (ReplayFast.packedGroup 6 0x353c68b428782520d2c14741298902343a00dc007003604a479c84d3050e34b466f947128550a1e79c84d3050e139c285834b91d22014a108cd6850f006423e8eeb05ca5754aec9788825304a426987cb1a6a22cc696412999c60bbc19d84d3111a22bca158d128037001c0948f3901ba2af46998cdf061a139c77e801a8253001c09487cb1a6a3bf41b14129800e0d2c147828709a60d2c273850d02523bf42738ce305de0cec0738885286610b43358eeb19ae34644f98d170b9a5df4c2582671f46191420a8557142a41fa1a5cce305de53c2147c4d31de10a1e0b68d148253338c4d140078252001a137ceb12366165419887110c322d8c10385310362244456b846f08d22bc4af1840282530bbc09441dd861e0a3a094c4e7061e04a2003c00703b9050e18283310d9a1ee42db8142800f0524003826f02ea0c3c19a82870633081c17b817506623ce4054c2b301510bde31489110553026c20140a98c523d7407980a884df001c12282ef01ba134c18788811ce1091606e83050d9a1ee40a1c79323665a244df40dd93c20372003c00706060aa41988777066a03cc28281430fce46cc75885951cee290475886df06060cd479c82070566530c442888710e23c6c6d98c29042e09ba0a1c2eb02861344117824485e7520c1364245a986223445787fd1cc1050e2688143045f3054a614143803218dc101830f134608bca61809f0d5622146d8814310be21c4613815903ca0b1448880b304d9001e1548245000e0bcc17b84e709a60c3c56a830989023984b238ca285ef0c3cc108ad509ca3992179c01905d6051c17284e705e50b9600c84931222100c1ba82e507c652ec0db84050b66198a179c2ef09a60c3ca7e84d31dc61224b238c8c85d7139c17784d302fa39ca15fc42d30250aa610680070a0a0864122c30f048a0a1e27397f915a9091679c84e705de134c1878edd1952069474f89a329e6221442f8ed11d3e221c416983900e201d444281a505de0c3c73b8db30ee2593438680a110f2155c34b824484335e9c1e78abd0f822434299852f0a62171c30e8eb1042227ac25e8403092e3d5435c8023181107760ee81c3043205240b68e7883bb070c0ee820d043108d6273822b89022b5210cc30f05de134c19e888d115e50ac73a41af835e52ea0e1c2ef0385077617781dd195a070e32781c283bb0c3c4d180a112da39e474f888d115e1ff418789a309a6221c416983900e200c4442885f2866069450c87cb1cf636dc3b8964d0e1a139c43c85570d2e17f476994f2838713a4bbe419589ce05f62188954811f023c0904175866216da0b6c7cd024b137ca56410f973e51e205fc31b2c5d003e00b8125041608041078213017e003c6bd8d7718ca33445f28aad1af9003e0928115017e04940078213041e080410580172e92043c6298b270a2e32f2087c10f1a522eac1a38e94821f235c496943302ea2eb40b6810f08762c3a0bacb3d2caa34aa05fc125017e05d408a8b5082eb005c05f8d7b024a084c6bb820119a2082c632815d91ae24b442f898c817f049408a81250416083c0ba80bf02ea049410782010416005c6948c5317ae2cf411a815c82eb049408a800e821f13640874147abaa14bca3c410f8c060694aac814710c102fe00b80bf197629dc5d540bf821e02fa0b6c13102d902fe59380bf02db029442e410fa5da043c41c415d8262349c5158d1b002e34a426c989b057e3a0a007c125042608045d48d25010e003a0a9c1852355003e092820b041e084c437800f069e5ebc8d64125824a37920a6c2f70ee25f2a0a3c2f70ee250fc3b74125824a359a095c31113e90496bec80171cd9043e41697a4821b13d4084810b00fe013c25640fd82ba07942bc818881d3084410689111322108409380650aba008c86187c10255003e00b800f01fa0434074820b0402083c5e28c3917ca306c5eb8c3518760bcca3784f7022a2c3a074c0fd001e005c092800f002e03f408680e903fa07fcbc58bc518722ff460d8c3b05e6051a086c0fd001e005c086810f0416080465d8c65193a314c65b8cbd05ee51bc27b8115164d043e07e800f002e043c092cd7b1ab635146be82f109aa0e349f2410f81fa0434007801701d207f4bc58cbb193a32f464082f7028d03a607e800f021e053409280e91bb1053600b814d1bf9049617b84d50f0624e4402880719da37e46ff81252cad043e00b9715029a043c074c0e91c95053600b8e9513563a32087c4d52f8d043607e800f002e06ec318978b021e0804086814d1af6356c6688d771afa0bec1fa88d8829b005c0dd978b0c6204c41aa9306821b05fc0a7954f2e920432087c01703765e2c318817f0fc64e1c155810f260e04c46bd8d5b1a8a35f46a4814789aa4f92087c17f24064494935940d224e03840c292b705024d12086c17f224a21aca039123030a4d0207ec20d0426084410280fd002e30e45e28bfd183626c45eb40fd84260834007801701fa32ec6328c810db632f207ec2050426083400b81dd040a084c106800f002e03f41798131100e221c42d943f021a070c03c8e4f0db63942086cd2911b2341207ecc810262320410c8dd881f70eec1ac40d1808a0f0c1e090ba80df0b2ca74400f802e03ec488806f029a003c107820703fe051cbc580fd021a034406682eb002e5e2c1a185d3291a) (q (ReplayFast.packedGroup 6 0x141410e815f09be1f9440787950c2a0b440d98967021611f4c07837507ed042e28287e5021647ec0bad3d702c3105420794010b2e4f0a085c32d043a5d4428287e51e721404079846108ce127c1fe83d70b1a042c0b094e309d205d42848ad482eb134c700941b1b1905862188e7482174eec27e91f4811f14cc2978728803f125c3a48a251eaa0f5c201949f001659d200cc08f032a03540ba8007032a023c1098149003e006411584cf11be50fc1058b9b172e1c9c591401f81aa007a074c34f0d7d007e109801f0902134c26780e911ba50ccb8d8b9c81d32ebc67e8bb6803f0bfc00f84d1099e237c1c584470a0a126424080d916ba030495683532505007e0a480e917360c943bb82ff09be1efc0b0968302fa0dbc00f40e9888e141424c814901b22e6c24084df0f7e5a0c95685f3018208645b040d589a6317a047c1750426001c0ca8175011e03541018e6081ab05245d080d504162c9206ac0e901aa2e92074c2ff0032297c2698cfd174e1efc14192ee811f05d40748213032a023c08585170fd639d2085c0870216078c10e80190a2e29aa085c31b0215023e105808e8217134cb54408f843a28ac27f80110636134c143808f1952143a047c4d3010e0bec0d28771063613ac17f810b107220f4416886910c629dc10b8f1b2e5e61ac14d808f1b610a1e269831b010e15042188e7284ef193c3218bb281d305d40ca800701d2084c51584d3173a1f845cb40e982ea0654003821304ee03a41058b2881d303a413b9801050e2e6459184310a0e081c585428784162cb213bc0e9172e22645cd40e9843a137c2a48277175e03a45d942838be6086213bd80109a633f45ce426f834a598a0f1c5171cf5023ea1f92cb2e12155c3b880310636069403888690bfa078c34b808e848b5cb43e0870711860a0c3288d9d031e171c3b14235860a28ba117d5a7152108ae2688b9a8407134c51041dd8c060bec36e4093810e024a0e1d5bb11ba293a0cacccf032a05d4109820b00b200641aa41b1adb6102a0cac1750426001c0ba8195168234b42698ee11dfa01642698b4109d60bfc28298a10a16070c66f88df071634ca0cacb39032a13ac24581b10642088414d84d30a1623748c68d188363122c26998a119ad06562458059167214140e1820b091613ac0d8850b11be628417f819504420a6c78d8d1683870bfc26f87bf29b2152497784a909324ab405e80bb19b20dbc1d241b189a2345a0cacce118922b1466e4175800e555a0b6c3052cd9006626f87d0800f045400c800719d1006608a8019000e3502074c31d0c9e134c76740c793d622fc97a40a993060ff200cc0e9000e0cc42818019018e08342828115060605240ba816d0fce3d7436882072e4a03ccbfe849905ee02a46cf8abf13ce2444b0a819481531414198830302da1f9c054814882eb0c643f3826e81bb05641794019822a1414063820d040e080c4868019136a379c2188d8917f2056406e933282870b1413640dd82b2600c3af93288033031c0ba820d02920454273801930fa0b946f38deb0be6235200cc149018e083427380190c6e0454269850b11c6242c6f38431028610c400c8637022a081c1728bf901ba37220a1c5f329a903762d78678818f05240d881c301ba140c2a281151e720884198877701e6077418284df0286031c48840dd81ba0454bef84d31e725274273850b11ba237c464882d287e37a408080ff148631f46f18deb00ea01c405092cb2e121ab43598386843310c432194d4838704540a481b103865ff408a84d303ba0c146c48c7d062a139c28588e10ffe237c41688dd10be069417c986b01fe01d40388de71bd20284218864329aa07942f985ff0bf2365c09086ab0dc61cda0eecdeb1bce035463e41c3921a06c408a84d32ffa139c28588dd18fa217c10881a51b120c541598bf902b23b44c0141b1822a09140d897a70f9607720d8c115048a06c40e181dd83ba134c26788df287e379c6f5872718f907766f88df501aa31fa0e1c245036224340a48019028e0b940e1891105524e7cc1582a71469070e08a8215036324340a481150a0a2af41e785c70c3a08442018373083626d424b8195a1722fe20bec2770bde25fa0b6c33101e646cc7588f8f0b2a06c42ac4129853e1c2431e40e9800e04a4269814901d204540b6817d063a193c7d784311bcd05f626f98970be605b470286430862624a094c0070251050e263975a8253134c28280e9022a37b43b9831d0c9e57c4b1b8faf127e250c218882d287e218c6f389b51bd61f2c17e8ea92e5e1e0c3c08d89014602842ab820d1dae31f2074c4d3022a03a418e864f2ffa58da074c1151bd9006e18186a4800f006c0038cce80370bbc26981dd000e0b3c003801b01d204a418782351ac904a60948abb1afe134c177819482530d846b540e98036001c09480e9028605f4269822e82fb0c3c273822b1ae1050e17784d31ae63604272817c81d30cd410880e917c504a6003801b09a604a46b58abd045e35a2094cd85157a0baa00dc007038635b2003c01b000d031e06397208037134c2738af4800f0524003801b025208640a187971a3d050e0a1828704060d566898d171132313a1a5d843051d08660948d150a0a083410c4129869604a414788dd286619321a5c34b1a6a347c274831304550d2e0b681291a32) (ReplayFast.packedGroup 6 0xcb407986ab0d9e1b1c3ac824b049e08fc3ab95c52efe063cb16811303520e7c1ed85f70b2e0e3c0ce8aa6835300140f680230215067628289b53042120450f8266811f08b400c81ff011d057e19681b312cd044653190e2811f08b400c81fd0026031c092822d00320cb4101808f02265d44257811102be077c16d82cd033904461168019065a004c0638203011e044c25781250eca078c2ce8e7f113e3d54bcb825e811f023c08880db2a0206a2088c125065a033c0d989670222058610e889f03ee2a940b0940a82230b6c1669792811f1db43b28469011e036c0884203845a006400980c7022a0494269832d0a0a080c3aa937b042e5d444da98210902287c18442178406085c11680190026031c092810b065a03cc31d82551eaa1a8420195c52efd085e02d94ca8407004c363822d0032031c196850504065d4410b847d136e1dac394859d15c5085e00986ab018e045409282168407004c0638125040601943b5847d0d56045410bc4d31ed250fc9658deb06c639ea101c013018e04940f1cae30215077e0fb821d113e002cbcb81a9ab32097a0ced8272b25057e2c68aa5281651d432f876707a2508a088d5012059031e009822d0032141408a80c70222140c099cee703e61c92088c29f044207f43f1830509be203c0ff81a8818f08b400c81fd022a004c2828111202a031c0998aa5068504ce11680190366044448881ff03be031c00990150eee07f408a832d01e61414099875f2e5207bcbaa95472b960f740218967033904ce009901509a624441168019065a04cc06d96752a02097c4f386cf28f207da099c1b3202a0cb4383839912ce057c32d975500865dfc04f876908fa5f7c7e540c7845a00640888911002607f408a81ff0806077c0d98f550136057c06d80c703c604cc3ae8a3083c73d54abd825f033b61cc30b84e717f22b541868bec82bf0cb4b96839912ce0ddc203413387b60f5c3af87512da50446116801903fa0454009832d0a0a1f8c18284df101e188c0ff819d02221d742ec821d05b606a2088c22d0032141408a87e309be203c099819d065a004c0fe81ff022217cc08a815f03c6080c08984bb0802593c0058397057d080e06d84632c9e080a0cec22d003207fc28281150fc6137c4078615060a07f4009819d0eba2a4411281a8833b14141168019065a004c0fe81150fc6137c40781ff026604442f986cd060a0f6c1ee949b0b6a3d540fb82db1b72098404f819d0c2e08ac19f94ed110d044626f86cd060a1dd43af875b092e06a41128223088a044408984bb08023d5429a411181e60444bb083fd07ad04ce116801903fe141408a87e309be203c31186150eea004c19680f30a025cb4ba8818f042e1d7c3ae97890be6057c0f182bf08d60ff41ac806704560cfc099888c8457134c5ff98951809085e28281150fc6137c40786150c46004cb96818f0e0208b400c832d2ea214040ff86cd060a07f407981a905b608743b48467042d08762e1940b0b2607da10bc5f30a0a1f8c3ba847d09261d6c97983fd0406078e1a581e2840710b454a41e389a62a5c6e9419d890226d473384d30df5057e544987d1dc60c4c79a41518c7e37b2009c22d0032081400940cda53611549d9401380260522029d24727165cec9aa4013845a00640ff83e90026014c1168019065a040c0ec80cd022612bc25d840508023c74223850509325fe476692ad23f6461c88c92fb11be013c014806b023e20b4044881f102e1fbc03d808d05f2134c07f40cd8026014c223822d0032141424c97f923f6054406681b302be12d20b0c3750805057e9eb82bd072e103c9e141518026014c22397f90a0a126408a82b326f5004e0a4850500a6111c1168019022a07fc3f387e502a224440ef8503060a0cb407981612b8a0b9c1db815f03de188c0d480130565058626f82db044a2a2c0fb83e10cba1e6420341518eee1dd43ee4053822a014a085cc2b184e22645e14053845a006410281490216014c0a8822d0032067428287e72fee47ec9eb817503c601740b0949e83c74f5c8fd832d022658b420a85b52801067608581510a0a12620bec5630c59054628287e7045a0064196821d2ea23ce40d9896703fa05f40ff82b302a257b49bd980f15f20e3c1ba8ae32a7a100a0a8c5050fce0544c07817482fb08b400c821d03fa141423381ff093e05461ba84032eee0f5a029c10b045a006428287e700a62444758839d02a25fdc0bad1fb2786103c9eb4151845a0064282810b0fce1264029c9111d620e748d9865b065a076410e84690a6e0fa42a681b312ce009c1bb805307aa603a029ceb1122211a408188b723f6461c9d4805300d6022440f948f0a465442085c14902160c1428284df02a21f94407879514ba126430a91fb02ea0b420a8c10b045a0064282849902a2057e0fe89110a06137c182832d309e3fac36886c905a212ac20380db25ea54042ce81f705b607fc159976482a3244406383052d12140c19687870c4618540a8817d0cba434c00980db02bd05f618296890f0e188c30a81511222031c281832d01e6063c2ea94db02be18e406d415fabc60e8c70a41519222031c281832d02a2434c1ed41519222031c281832d01e6063c0af822502a1031e02e80c682bf07fcb92952682a35404130825d02a206741ed410b860a1dd41168019065a))) (q (ReplayFast.packedGroup 6 0xb9600385bb08710aa6442857a851f5c7cbc84277885619ea10cc19f0bb90826b1687b283c7187cb1641c38f520f9429b41a98352070c88f83c12215070e1e383c327b906a688b93f1078a4f4a07dc0fb055206a423b83b9274506a61e2983a810713fc0414149800e37646e682a912c9029e3818a32804362a430186011931004e301860118f5004632781e2800f004c0538149022a00846b480110292134c01080071e7210c431f88b3131e34e2003c01109a6008400384811166350a003c01109d2001c0fe81a909a6008428588e9100a3be46a041a989a600844598c5c802305240108011035204546a541a989a6008400889771b05052610480210292134c0d48b5311662d1a0d4c4d30042004456081a8829300446a58ac116ad008600382010042052400381c300420bd410284d305a203fc41594331b125e746f341c38042134c54c81c30a0a08644da402189a65f1c010421da86650ec3b9831f2e265e44b3b8f2b024601fa10ccf390235082610080068387134c7be8442832b220c14a40a7840a001a00cd43f28e5001e0ca8019000e070c0a480a719d1070e05381c283c718fc677414986262ac2053c0a7003205240034195822a0062053c019022a004400c8007088620b444384291bd90066053801916710526104844280330654053801902922d3410497a48293065405380190292134c5a6831d088627dc41594330a862e5c5b498891735065605380111739029e10c80a7032a13ac26981e30885086605381c380223462053c5170032029c0088d6c814f229c22140219bda00460098010802b1f0438482e48023008400a8277002a2d34560801080b3032c23a4021802600546b48021002300540088d40802b070c10280a70292070c1b087c1045a00443bb805901e60cc47608abd2f4e3ac44888651041a00520e1c4d32f8e0044221882d11be134ca158de681ab50ec5c992ed1a1d029e0538011088620b446f97fd051d0196188821c80b3555c008c2010426019418087bf00b2001c0ca81490032004475292ef09fe17cc06a8b4f1ae229dc63140d5890208640e180d51ae1086610c8b52838712040e14059822a016451584d304261b4c221882b105a50ec46f82f280b3019402c86d3088622a4008882b09c613fca1d8f2d140d019600c8065000e0654269821305d628ac17b83091ae21fac5a743098426317c3fe8b5311be50fc393830885ef2d5462f8d7285d7134c10982eb04260bdc44c8a210613082c58d42f79afe3b6c5a942eb89a636045108b5480cb04541758a2b00ca110c41688df105650ec26886d304260bcea158a0917410bae0328213088620b446f954309a250ac73840658da6084c2698443105a237c0328a2b28563a12032c213022a110c41688df014a0bd4269942b09a62ec474b848b00c90b96195960f0ac23b9cac686510b9e55dc14642cda3e6468c22a91de85835fcc09882c105990b460528d4085430b1c56f428993d63ac213bc205000d005600a8289054108fe13b823f167d0b3e5498cf5062a364a0d4c1a91a8d020e3d4847480ff1064041807f118a1fe42298699087905c637b8170820700b4081415b89da056a0f2c30f03c90b3617c85fa857f13d4309426f862a09ba154c47d07750a960008a38850f603cb7e41ef862207ba00cc22d00310a0e2578ada828b05fc0a2425d8abe191a12ac0370cad091e2d68b7e847f09dc565406589d60194285422b8c160d02111c98711f108761878b42842f07a468042038c0639720f7c31f063633d20f1c82b105a6164a1d94330791077e9768d32836b38bc28b8cfa83533d1c6a5419da5464f5422693b882fb18fc33b4175920651ea0b8c9411e1905be31f894a82c732bc5168cb282c338cc650415f95920cf20a8c5910bb5052e871959525a504de0a88de6824b36fc6f0410b82e22aba063c3e11521004e0098505018e046a081c04b030223ac0b140db865e101c0f794da818f08b41008018811314bc298869c80cb5d5c46f4013829208b400c82050025014e1d693bc803f12c4b214013802608b400c832d0a0a031c09280532e164e7cac691b31d62197420389eb0d9e04dc0fe891101b65404b658065003e1db40a58023136e05d2029c22d003207fc11680190a0a03cc00980c70112088414f816f06fe1f2c1ca8125293e042c081815f045a00640798013018e02241ca82210f960a7c1bf816f293e049408580530d6218ea029c0130a0a08b400c80f3018e02241ca82210f960a7c1bf816f293e049408581030b920e7c3958f5515c25ab400f875500a64e32081cfc503522b8c08181ed092e0954575415f892e17643678aea82073d541eb408f8eaa097a044c013011e0a9c15280c7024a040c116801903b206740ef87610296057c0b0940323f64bec8c391190abe00cc03580470112207c0be94851d1604fa0bed5ed03e64f0c20e940082c314144da98210902399c1ae8e6082bf0a9c0a581fd065a5d44067815f02c20b6c16681b504c200fc0be840283bf08b400c8013011e07f415380c7024a052c08580232bda06a20a5c1fd1eaa052c7b284028353008c0f981a9210a440420e9128835306a49e39201083a50420d4c187237e4b9c20e9308829707f419680f30476091c7aa814b2b8a18b4201419d845a0064009808f054a07f415380c7024a) (q (ReplayFast.packedGroup 6 0x1c1788337110a221ca1d943f075e10c427243af8a0e51cc0f483ae8127024c1f24431889226e42284093886211142218399012611322d9c47d092a124402b805f00ce02f4b988ebc8b4f169ca398b9b13e2345a2d3cd010b3b25e45c2458d9bce162e38582ef066e2214a1d8b9725da344a2c4cdeb063333a418c8b668b072f643278c408afb0bacbcf874a8af756dc2bcd4ff05d64fe22aecc0f00362fd45e78c1303d22c1a2acc7ed2c7912ae0c190be802312ac0088e048a1b2f642868c3e8a2f2c145e685171809098613082210565154e1598d9f056913460c3935a86e30b24b37435789a22a541b883568a17505c130856d0a1500661778019162a577c619401985de2c2c77495df110e00646174549a6a64da41f791688a8b0f44a7245438a7e02ec5c3454184b229841594535867e221c41685f51116242c6158d171ce62e6c2c586671cee1f0c73d453386222bfa298c3112c350a2e14582a48a5733a418d8b688a4734dc4bc8bb88a1f0bf42dc450d83d2530c4198bb28a0311a41c644ef8c7e190c68644dfa8c215ea268ca9509a20ee41d090f889a343ac1d69392899f11b4a2389a0895b140c3329410887b5064a08867327d1024e049843c895700443218cf487ff13641ff446992f2138a21dc45308760e2c0f48352884b373c6e38a3716ca33940498bf4876f13444f884e286b31f8c281866527d10ca613195f70b2e1d2a162c01709bd079e189968c83cb137432940f389ba1922042c2a70ed50206217979b120e509200dc11700360d4c04081fd069d0206212801714de0e2a00dc115002e0e2c26c801b09560c5421d80812c8e0d3a040c43b002e006c255801707160bf418a8339110a21c442f88870c8606ec1ae8207076e05640f381e50102021416284ad04d9006e1c580f30652109426c830f2986591c443801b069d0ca61aa811508760c3c35b40f387160d64079835528c624e44028429084903ce079830f084903ce1108329071603cc3358469084a0bf4a8989f5110e3c6c181834e88d30e2c17e84d90442076414e829b0876544cb268887042a2994355882d06062b42212c11508750f9e65383e707ee1fdc65982ef084a045c596442587ee1fdc277897b18b20c4cb8e8c7704420a7c193918d24d10fde00b841887cf5e0c65343a3992e0d9464742df89ee0c7cb988108850f080424442718a5e5dd2127d09f2506039c9074203808e01348f4416182c2093c3028202849f1b6472b421b9dde2c843018b8e838f3bfc5c541c387b6106a0d1c1a3038d0526bc2825e8243027c0884113849e53d206ec4eb067e221442f887109260f2406e8488819f475c064d363081e4dc203ac991041a045455e83310a02044c06780c9029246cc234839d01660f9c1fb8075050e00e410882b326c901d600b97df0dbe10040e183a309a212cc21e888509b2301cb62830d10e261941b58271040a01c403a85fd099e1ab4359821b02420eba0e1c7170e220b7c1b9837503850fde08a80170a1e10020e1c1c300490f9e38b871107ce12641ea80170a1e0fdc212850d110d143e26b89df00f2110c78384a28a1b50fc41697df1eea135c20c834f02025c24761848d13090f9e16f8402874713442598fdb0879052608a8abd1292194429b8659121a1ea41988501022611a41ce86df0166045400b81490ace15d40a281a1041a0f941ec83e709d61364c32870d03824b4a0a4c659022a084421081270a0a0f541d18149076e12ac1a984eb05de09ca212c419080e3f6c212450b807e0e02284c39902b212a2283d2ed0749141633f840289fb0ee427e410b864e1c740854007800e5722281c0072e91003e003800e802f001c00b44fd800e16f2276c00716bd13ae00394ea89d3001c4eb44e7800e314a272c0071679138e0038d2889bf001c74644d3800e3a42268c0071c9d133e0038e4c8873001c21c44bd800e2aaa25ac0071cbd12ce0038da48957001c6cc44a9800e362a251c0071b81127e0038e168933001c71c4497800e2e52249c0071b5d122e0038de48913001c6884481800e39aa23bc0071cd911ce0038e6e88c3001c7104459800e37ba22ac0071d01114e0038b7a88a3001c5c4444d800e2daa224c007175111160038a508887001c6fe443d800e376221dc0071b9910c60038df8885b001c6b34425800e31c220cc0071975102e0038b26880f001c6404401800e32921fbc00719710fd60038bd687cf001c5e243e5800e2ff21ecc00718710f3e0038c3a8793001c61243bb800e30d21dbc00718190ebe0038d04874b001c6924399800e33b21cac0071cd10e360038baa8717001c7144387800e37fa1bbc0071d290dbe0038d2a86c7001c7124361800e38aa1aec00714f50d660038e2686ab001c6a84353800e33e21a7c00719210d2e2ef857c85533cfc1544341a82e0f5a196c7c72445016638d8058864b1c5cb674321a4a248540729090861313743e7851e85ef1de43bd818e85d7045c17b85810b920bac50085cd092a046434384cd06120c845988b43167e2cdc599830d13390c8668b8ce909ea335c17888fc861328042e682f702320c2419092ed13e250ec44283250af6379a192cfd71c050c8671f8319a5da50ec442857b1ba90c265cd8b85172e26e45b442f7892a224a179c9f116290bae3e182eb065e05ea175c6ff2d21) (ReplayFast.packedGroup 6 0x22e2d182c5030e06148a5806b005201ec40b88bb081e10e405b84150ce6104c962403587d206ec2ee827d06860ebc06883b7218642e415a82b3045a09940a9808b006a061c0c2914b00d600a403d8819112e541c07380e52576487404d926e806b0504857905f00d605a403d8027006a00c485990892bc65e5cacd41698afe014440a8817111e22ec0b48439010e091a0a0c18320c201ac01988472a31022e045906b217601ac019807b1036212c0a084150ab64474209c6fd0121022e04580e7082a489497f97971129022e023811f030200b48af806b00f6205440d87e91096022c21b80e7263a54ac919415382a641fc8e48181236d054e0a99073030641c20a9c18702a503461d785dd01a206a483e83c523ed06a61e183c120fd03461d785dd07d206ec19890c321720ad415983c307820344116826520d643340d4806b00660144005807b2956225440a8577223a223c1e7c1e102d10ebe2ee83e90376011416283b701f60d8c1d785551d66419c1e39178875f0fa40dd917b1d6615342ad855f2bc64f649ee800b0c526014a554363a0f647b41e391ea868709f42ee81bb0a3a11b4b458023076e309c21780450686075483d4343885e4f7c36a85ab010e2f6a0ead1c723da468c8f9855503a90cc621782ad8ff62c4213ec5dd07d206ec13e851d00460edc15683bb075e0f3a156c2ad07660eb49ef427d8bba09f419883b7055a014c1014331858a0d0c19883630302103c8e44363881e46da198c187030a0cc21a1c1db062a060c207907284fb17741a182c5016e24dc0ed40b7816e4c8c0c092e0816f061c0c292bc809b024c26d83e9022e083410381fd041606ecadc8435009a02dc27d84512d4e147413e85dd06864b2426890d6868717741a1427d888a0f6a05bc4db086a56e405b844507b6147497393c727764f2c1b186710b0502de26d84352b720fa40dd85dd016e147413e83bb079e0edc1d7c3c5278d02de2ee95b907d206ec05b834387760f3c02983b6816f1774adc8449016e0d0c029818700ae4f121a1c34320f10d8e8808187278d01360fe820d0126136c21a8117040e082c026841306c613ec2ee83af2d4e474c2078045030e4d9a1d7c47b075e116a23dc40f081a420a1b1c20b03fa081c1068093022e0134209827d0bba56e4332844906c611ec256c2090756444223dc66500ae103c84144498cca116c101805686c71774adc80b7081e0d8a13ec5dd2b72136c289851d093600140a582b501620acc13c881d04fa0c0c23d84c1098a54142024413ab7211141ed851d0892104c2078045030e4f7a209d201030e46fa026d5b90376104c22283db009a1474224445192de354a224d10f081e4212222d733113610ee1b9955e809b0e7c26d83e9009a10d464d9451008910d679985990cc617b4202404d809a10c4207840d236e47fc4768f330ab647f2218d57522f647b4034806b15e5104eadc83e9037617741db82ad075a0ecc10183f98a3a4f7a156c3f5055a103c88243f5a0f60eac83f42ad875601141569066879f43e48329079055a42d21ddc045276a477c1569172876f2c1c5fa8979179d0ebe20e907a874b420c206907886c7061c8ff840d23c50d7e207834286b314748904343882a43f205bd5b903b656e42ee80b70a3a46fc20792e6816f02dc1a1840f236a03948cf4343ab724b7c0729270816f56e440e80b723a50cc620791aa862b41fc20790f8858b011499597d7219106a685c820901a2047c07d83e903760f0c1e0906b20fe4334035803300a201ec40a881b111e1fa4425808b028229d4290855b0abe01740b480910352429c0f086fd2c3205ac93142098406014c1e083a921f1014e1e283c300a504a606c806114e9037617884de8127005c10681fd04160b1406e863701261f9c10483150251082600b891106865ca497a8745073a0f6c1048203138e0f0c01c4315841655f2094c4e50c86112206ec2c5002e083410580dd02524dacb94811a8253082c06e82c5041a046c00b89112e524bd41ce91d5081e4d7a06ec20b002e083404987e7058a081c0fe87ab0236003c094891101660374245414382b20c5442f887102863b42101c35f0406604a104c017035a10ea101c3c707624ed20d6c01b06c5024e162800f060608340fe8359035a405c049820304420cac6cf962b03963e3c1044203a21e45fc01491f500d606ec1f4807b1036212c80b800f045a081c0fe963d26e20ebc022889d0271024e0d6901703fa0834adb82c5001e0c0c00b82070416024c42b8331289658ac8219370835b06b484291371e2e07f410695b7058a003c103820b03760e9410191bf075e475a101d1e9075a080c014822d076e5bccb1243b78302061c8e792012c7a1584a7f43af801e082c5328331023506b6207820b058a0e9408d8fff058a1ddc007820d03fa3ac419889130b2a06b48219362874b0a2408d4359858a082c4cb42c58416046c1058017041a07f433285030fc648241ac83a50732103c16293ca874b082c0fe820d002e0d6433285030fc6482420793cb058a138c1d2978306dd0b1610581fd040e083400b83590cca140c3f19209058a44a48299191001e56e49a381590302061498484ad03a207241b69419086a100c1f884b2858b0f941fa83d907760f3c20983f88127005c04983af002e0e341db82c4875f))))) (q (q (q (ReplayFast.packedGroup 6 0xdb491d840f2479048618182250d8e096a01dc20b040e083404984db006a12540b481fd05d619945508a9100da170c0018117037600ec094873d0e9e147c25d84f9292a0db436381212bde050488092e7005a4c320a0c14102ca00b49888a0308964c5a0b2c40f00890506332841d0273103c88441298416081c106809309b600d424a816903fa0bac3328aa1152201b434885c305ee000c39581170376029c28a8743045204a41328a33098252541b681392bde4d840a0840f27d505062b5840f254104e609c90ff081e442a09cc139005a011420792e482734cc42079326825319945508a9103764ebc09c836d06ea5f440944139a63e4b6c01690f0814f136c28f8767097e58b430783490396074cc2d406d8eae01b201dc6910e561aac01d806d8eba40ac28f84b92b4e029c155403b8076014685880e7259900ee2af87a1046254ba001c093006a1cac26d8117041a081c0fe820b0376000c01d95b906da16440268403292a18641cf82eb092a130425d86910a3e1d743a1874f2b4e02ac83a806d027201448d7802d238504e68ca802d232d01b68de802d239901467f78231235900ee10581fd040e08340498035000606ec03684030c4e04ec20195d9022e014424a8f6d007641ec83c908320ee0e8402b40518806576408b83d51eda04e401dc051007504e683d908320ee41f41da805680db07f4103820d012600d400185670276199403683a520f501b60fe820d040e024c01a820b022e000c2b3813b0cca2a844ad81af09b606ec0368141092a170c1ba8a910d2204e438187430e024ebc19980d90a3e0184b1680250396074cbde41398cca1cac01d93af2bde0994af3813923ce47948f091a1089e017a09cc6650272481c2b591a68273017c20682cc807719940ed802d048e0112016c02d030200ec025880b1012145ca42888f2a1204e4290855f05ea029411195ac828319942ae85d900ae164c4b0413b8af215f2036c06d23be0f0c8f0854523d101b61d683b123d615148fa4051873e0fa42018f6d00a20eb41d391da80a346c48e291df13aa4762026c36d2016100a001c3e903760134022907b226247b401681870aaa27b4a84800310960a5c034839f06c60ecc24883bb08c657dcadc81d4809b136c1f481bb009a56e421a8051074a04ec036840d23fd01b6036818728a101b664d806c8277478c8d8912f030e0592028c051078a0eb48f1405187ea41e2026c04d0352014483e851d210901461e291f70a3a4802026c15307d206ec036804d20e647240b2912c809b054c39581bb00a20132036c72b236e0b9433891bb237e1f0c3324051837600b401d880b290a236c09d404da0e2416c22e907e806b0fa40498117041a081c0fe820b0376013401a816900a201b4839907120b600cc0a0815320fe155446d857f13da210c001888f2b5a09941599074828341ec103814129fe0e92036c051041607f4103820d0126045c0268035073e06ec03680452aea471c0c0803b1016521409c88db045a02948f683df015648f2036c0510126082c0fe8207041a045c026803502d20e7c1f481bb00da05042eb94ff0aee163c0e682470302076e4d791c4839b07340ed8247927a46c20edc029073e0fa40dd8dbb03b647748f2920707a2213c8fc41db881a4714025803b1012309c447941c839b44bc206913480db054c09d806d225a44ac01d802d108901b601481652356012cb12880b1012203440b888f117a01ec204843900da190c8268b0a82cb00a42aa88db13da212c00196028277472489991b7007600a440594850272029411680ab23390146049820b03fa081c1068117009a00d40b4839f07d206ec09d805102ca07340ed83db0a3a008c05b840f22e9076ea7f840f048e00b40ed80b722ba58048bb4247882a4b8a0edc181082a4c920e6c047008a55d40e685d729fe076c0c09321083a4cba0edc06910165214a8481390abe08b41ef96af26d905960288047041607f4103820d0126045c026803502760e7c1f481bb028205940e6c2c50861059626d808b03760e7c1f48165082a4cf20b2c41501a3462497f8181016d014610581fd040e08340498117009a00d409d83e90376059402880d1028244148358eb3082a156c88e86fd223503460b480d1039a0c52068c0d122090146049820b03fa081c1068117009a00d40b48051058a0504068d4ff21ea10748844051841607f4103820d0126045c0268035027605940b483e90376076c18a8ec720d6433476290c300d600cc02882b5056601ec13280d1102a44744478585079d076e10581fd040e08340498117009a00d40b48141039b53fc1af41698c4e10ea0a0c20d040e05020b2c207041a011485d81db028316441b685d70c4e100a09dc4db07d206ec2d1802b006e430c7a682c5056a0acc1168141153e076c20a90bf2b6e03461108665256a165c195854a806f0fa401b804503b6105485f808bab6e4ad437e8597039a101201bc5551d6641840459509027600dc11680ab20b9022e2bf80511086223c0b28087161500ae1cf83e90376011c045802b0aaa14a2015c39f07d206ec022890f016e45348a5837306ea00ac207914e805706ec1f480b71dbe136c068802b082a44ec8ab80970b964ad42cb8a7f031d03464809601101a455c45e86fd087219cc8aa40b7808e01ac0148af32c49) (ReplayFast.packedGroup 6 0xe400081891a0205646d08581170a199c72040018002168c0c2803b0ce619b49b89333202e156421e403b8002037c9f38671268a4e1c2ac941880735f8c0c640378032024c08b81cf041607443408003040e07f46f58037007212546e480671baa180421991068073082c0fe8207041a024c08b8003039e074434080191bd6505c18c8601007203ec1ee8424807315a409d806d00224f848c583ef275900de5fb8b0513e22f3201ad3fb224e00b60738aa880330064001820b03fa08340498117039e07443408035005a024c08b81cf0416074434081c90006081c0fe84fb0a3e12dc2a98ebb0b1100660498117039e082c0e886810006083410381fd0a2600642b485d729fe163c3d7802d006b0cfc443943f0b4d00b66f580110a1e375200cc20703fa024c001802d068256e4105820d022e073c0e88681091e0064a0b81c915c60ad415980350b5a37a419f8885110e50cca1f8036806b093401a40379c7a3b94a3985531a662ed4b3c8e9a80332fe400c8c16805b024c0019417022e073c10581d10d02083410381fd0bba00b47578c08805b126c2ee8eaf005a2b8c8eb8d1d007500b615a824d056600b42d68035805640d413f8a64805b38f46e88e3101ba2dfa015d2b1224203849324003806a00b404984db0006074420284c90982081c2018e932c5a073c0e48001035e045c10681fd0416010428f805f007200ac01e8a650476154c159866504fe1fb404e94bd00c20f2c02b843d006d00ae75281d1080a0f842648e93039202dc33284351f1e367c57180d9022200acadf8a9a816f01ec6138ae323ae56e40644041806a024c26d800303a210141f084c9080615d41038e93039206bc08b820d03fa082c28e80b706160344020812101021eb42c6807baa9a01ec9c1867326fd02063ef833306920202090c0510d7a1f7a028c7c30aa5010610581fd040e083404981170006074420184db080a0f8401a851d035e3a4c05b830b01a2010412b80510f5a03b42c6807baa9a01ec338937c823b03645ac824e80a33a4c12b80410aea19943ef841b0d8e01440c740d19d2607447ae88930b0e010412b8a730cca0146bc48050816f0f842648575039e072414594db031e070c1c98a728153004407640818fbe0ccc14f876880f719bcaa6405f89b6147c2478a728073125420d40358126136c00181d1080a0f8426484c1080615d41038e932c5a045c10681fd041601b41b680350bae17742c783d12bb600e47ae88930082090c12b82a506160146076823f0022017cb728ebc8073024c26d800303a258b4201820d040e07f408b840509820f8401a85dd07a2147c1b685750bae163caed806d09923a4c0e4820b0fbe367c2a980d90b1a0134028803901ca438420a907480a34a1c3379288809b4a0486c80e526c900d67498035083500de0da8b7c806b1254548851f044a1b1c494402d8006074447384028057310c5898c0103d22f6a001c09309b6045c106820703fa082c0dd803512b6000c016802b073e00dc026877709f61f0c2c086871aa612442678357055a430c7a6874d0e9605ecadb92b501520dc2026c04d0a1a2ffa026c665009a1054028840f078a43f485f95b903060472026c665058a116cadc823f040607bc2d9403787d200dc02685af00f6019c882407b8b5e19941cf83e900a208fc33781ef00ce41ac85d911b224243742d9806b0066178407d807b223e3a9c40d909310961e82028d2ff223a06041d6811d2b724f12026c6650242145c04085a906620114759917c806f0e7c26d83e909f61f0c2c086871aa61244267803706620eec20e8385082e2f5415f8b0c806f1f0c011402b805a000c049803512b6045c106820703fa082c015855d006e00ec27d87c30b02354c011403b8076021c5c08b652f062e0a01dcce5135633fa01bccfb010e2df2015c95b09b60fa40dd89ff092a19941ed95b9006e01340538051005600ea053c58b00210136162866507d206ec026841500a34474068933c809b00ac338803b8956434201bc66509b60fa40dd85170a1a048401d802b006d00ee88e80b7231100b60018093006a256c106820703fa082c01d839f005900ee03685a3022e277402680510e9600ec05385170a1a02060948aff01022c5a094c1210662021c4a58bde824308fc043863f17bd029e09080a680871764b7c804282431054574875d0ec21ae2053c0a7008a42fc1d692e2814f029c87e9109075244543b090e0814f060499283ad265d00ee01d855c80db15ec332403b8e96015c01d40518b263db42ec80438ace100a01dc03b00860604992840f265d010e09c90fc80770594971402d812600d426d83e9022e083410381fd041606ec175849502d219945508a9100da0484055803b06d252541ea8043097656e428f87430e9e08a453a805d005a01446dd881301c6093a016d08d243e00b4916403b806a024c0fe820d05d619945508a910416081c26d849502d201b409080ab000600ec053874f0a3e12ec09440a7807600d42e1809303fa0834175866515422a44105820709b612540b4806d024202ac17b81170376029c28a814105b60b7411386a7275e061c16583fd03ad061e917908f005a48820a0c035041607f4049811705d612540b485c305ee08343328aa1040e136c548806d014e1d0c09080ab00061aa42608129a92a)) (q (ReplayFast.packedGroup 6 0x466c072906e8283013c0a090892116060c2aa81668283039407b90b922823e6c91840d7a10e483489c921b0ba2464a006c0170f9a059426e851f0972278c17185bf040a186c30883490ed606c4055861f0032084c0b4862105aa06e414c800d0b3e60741ed83570dde38340a091932426103c90a401d84fe09ec06b82e7003a06e204cd5b9052a0a4402e809901ad05a608b801682cb02743e68205002e032429294910d1e1d5c0b2409d813a005a0b2c7550e7a0b2c1648c6c82b70294216414196b20a8c0a780bd1c29027633f815b0a4a1a0c0a08019135a0f7404e832282b71f3426e85250d961a0c0a0851f00321fdc395944703c60de410880ab00a61bbc0ad4141828219f43aa852481d7125423e96210fee19ac08b8e0d09ae03fc415882f2876209c0b29213242e482c7c180ea82cb053c5ac89e5017a0e8c53c8dca829f2c1c5a48b6505822c7a0a0c1410cfe14920a0c2110e561f343fb8019092a1b2c36281410e7e1d640b284dd0cfe5244164817b1ea2588408b8495288e0d5c0a782c905961d6439f84952af656744ca826900de430c0b48bf917da308c4e68b0a82d32c045e58bbd068e2f9a0b2c4dd0cfe58840b28f4906f210142f6828d2186068460441658cfe511c28286ef015608440add6210cd6053c0ad8e0d02ca44fc1f6913c82cb0fcc1f8924882b7493c930922724aa49347c18a5320b9052e6108bd117820d1c58441418d960d3209dc41b30dd04e618882f1067a04ac4e4810d86222214443943b021904d65378001163d00ee189803a8253005c2718287000208441cc84e7072a000c09584e482431a4c2f186f5143500b626c81dd005904563e98f0281a335a40688e708163038c472407585e20bec203404b802e128c08a844301620e341ca804b00ea115406082ef02420ddc37b830d042208141ec827309c5048617784a308aa03041868eb12ca61b7c271827304220f6203ac0b1071a04541ca8075040a0ddc279844305de25d4271404b822a02c41c6839502420ddc03a8395022a04841bb87c109a6128c221830d08aa0bbc06086eb090e23e4b628a81110a22242bf88c9104e1ffcad480ef15f6028c02581850aa2056c975412189e6110c177977d0c9e081427141158162005c08a838c81630e541098121072a005c6f584a302520844186801707b204d422a8ebd107650ec43a888501760c3400b80b1066e138c15c826c826b005c56c84688253005c2518deb06ee13dc0964121802e128c0908deb08d2264c17681fd07ed04861ca87c90faa1f6c1bb84a32c96134a089c8392bc103a606c80e882230bec09a86090389014e101820900a612b487b40dd8a8614fc6d140d18d6a39ca064c4dd002d02de538822901ad02c656c84552bbe0bb40fe841881531f642e683d30ed6514cc34409d8b9a165c1ed4093814a35a203ec3792b9a153a036d35924fe039486b405180a20e6418e838680a30c4c187836e80770bb40f5833a8073188c4a74003800210040018a6f022a122a001c01708ed0006000820b00a2000c049811703fa2da46ea89f119d100de6ea852b16d235045438de2803313e424883088003014400080030126045c10381fd0416006401b8b0b182e27c45e9403780760bbc01b8337110e20b40368039170901b60528891170900ee18589d10f3d00e65a687f716720bbc187833700762e6201bc2ef06223ba4443882d006e135c44889f7013e0c1c4f88ccf128e346444989d105620b4c2a0403785de3ba4442943b25da340200cc0510002000c049811703fa006426c833f110e20b4a1f972f11a2027c49180370a21006600181fd0126045c1778065066e2214a1d8019171e4bb46854019800607f4103820d0126045c000805117360bbc0328337110e20b444880a10146135c44280390032010469b40398072019417795df066e221c41685f51116242c442943b00da13d497694f91a422bdc670406d8c6e56dc036806110ae16b41b8807d0296008c058817a80fb1f0c0ef40618cea0fc433c403980be00e460f82f317b900e626c97c70e422f8401c961a80bf0c3c2994051841a082c6f3820d0126045c0fe858a8073027c01bc3032c9a1c3435589e8800308340fe80011a26024c105820d022e00046f38979172d00060018093022e07f410580011a0216746ea402d8c8259e4b34943700fa24fa000c0930002045c0fe8037005a01443de803880a31e7c17784d7139e0cf403b8885110e20b444880a116723464020c4f7043900b601b8093000214740e781d1022e083410381fd04162ccc5e6802d19ea01046f587cf124233c408985732b7e16b402b94ff0151010626b860105fa1b9a016c0930416081c000851d039207443de8deb0c02015401640378126000428e81cf0392074408b820d040e07f41058037008237ac300805500be00b60289375005a437a02fcded0c82143a020c9211126044cadf89f10081015e9be936707e2459a020cb730c8200f633280ec806f00dc44989f1067e0c3c5ce89a5110900de01b89f1061e1c8458a8bb5067e00ee2d6888b121658ea01bc30f0e421f0c01b8bb90c8214d201bc6670a4500663338e7a8003073c0e481d10006024c08b820703fa082c3408019006e000401c830f0e4227c45cd4039867e221ca1f94731a2d000660b82ef124604bc19b888b10b2) (q (ReplayFast.packedGroup 6 0x79400b41b1822e000a0d7c4ff064906b6296801683530324c27419b8fee005a0cac00b0579061e5c9800119460cd439581870e1e343a0c3c7bd030e0c144e24187940602ac0bbd24703fe0ad2058cca31cce39840fa8de2810b13dc26c80b10df500760c384910f8613fc28f818706a2124427f87070962136c55b847100ba22540c387c30e0e1244175876302ee29642c0808514560074ab482ab30c251fa0c4c3b50035061e042800e821b04341ca4085810a061c3e08395145604320c3d39f010a28ac08d408589fe1c1c3e185810922296404282830a3d02163838a2b0f8612441ad82450f0a0b4c1648185054e02140cd8258830b000410a41838b1e24ba0bdc161051e086c0e340f5aa8a527c0bd818f07c203d401281b7297505ee21f87150d3e5aac1f180ca82e74a149b980e521b905a60de803882cf007cb16840508ea0f845764165849e038e55c80e301ca42320a7cadd0642038c07390a28283445484b80e3215503ee07d83dd003504e600d85dd01f504d67388e791bd2251c5cc41218866006a08ecde71cc239d477b8e7082270fc4b22410d8006046a075c385003503760528c6081732e6c4ef8b22816f0c143e9966c8153045c00182050729019e033801a80a70f6c029801a80d71a4c12a40378a92458c1f69164805b0f5c1ab801b8036372408c8213035a114c0168d950226005c1c58395287e235c054402d802e0e2c26c81ad08a60e541ae820106a60c6c0168361006e488c230989b1d7a13841aa4037872a0d740d68453002e0e2c1008353005a0d843e28e1b2a860d5417f829b04423c6c4c0401b816e383406e8121093e1ef47528037003601ac6468cf70e1e2dda05bc037000220c4646407d862227d4086403780fa037470c849f05de00dc24f8e152bbe02e201bc7c309f6124401b80ea80fb01f470f8121093e1ef408e889309360bbc19b8887105a386448b8389016e3dd47068a2f0c3e0a82090ce1d00d6127c67b811703d22dda08ec30f00d6127c1888117166903ae38386e108e902de24f9621191901ae03580b701d604ac08e80dd016e01ac17695df0242264c6ca4121a446385208ec49f01ba1ef470e40eb893e03746458e1881bb01f470f40b780fa02dc3a0849e816f01ac24f84fb19160cbc05b8b7d026a2e043de84dd0a5a1ecc5a486df10622dd423c8e1b112611f449380f10d5614e46ca406b80fa01ac197849f01ba274464640dd81ba000464a40dd893e322c06e80011925037605b800102722c7a06bc1ed28d501f6177942f01ae13dc70c807d093e1f4cb10831305de32344be97f32efa2214706943b02da407405586ef082a496203ec0d71c3a127c03e84f91c32037470d84910fb200dc15440dd94da016a03ec07d01af127c05cc11716ed02de08b849e815300041a7409d86260bc435b836b04ce115c0f381212ef9026604e94130132507a04ec09d0e5a1ccca02409da82a1cbc9f940998e62500a03ec2ef2bbe3852035c001192d016e178831306762214a19967709ee50ec80e88e5110e50fc416972f2e124b2c75485570d5a00c453e80b9016a01ac37285e3147d00de25898a4803b13e44ae400d8efa19ac006804b2c421fdc08b801901b2007408c82110556281401b8f49016e093c02d877d0cd600340258019013a23bc12780ed01ba109c20a8b590b9a474a01bc01d0efa19ac006804b140a1fdc08c82110556224c00c811701b202a405588ef049e047421380dc803b1df4335800d00961fdc26e801d11060c0447d401d8efa19ac006804b092a006408b80d92c421fdc26e87cd006e52441b3879500fa1d5410282112cce02dc04c90c322a20d5c70686ef16b2007205bc77d0cd6003402587f7015502663be866b0096084408b80d91382026406e920e806f1df4335800d0096125400c811701b258843fb809d0f9a0ba418080ab016e1a3c30f95cd0f1e081410887652d0e599c8618099006d02de3be866b001a012c3aa86890a4902664e0801d00b7016c58180c11619016e05e80bb17dd00765519214801b1f340b2861b0c220d2400b84dd02d2003400e85bf0eaa1d841718795044e0b24148829300b602da00ec165002e187c00684952b9a11f40d886210422599c00c821302d2137430d8611069217cc4f28205003a02cc07583570132220c174803702822da40f780d700ce0b7c6f641418f3e0cdc06b888900ce54d201bc037170a577c71b4099ab720264861830b01ae2c245fb82ef2bbe306206bc0d715fa2c1475f8afe81af270426b80d681d7005c0d8801d003205a4006849502ca188410880b3040a11f430f821313ca383437784d7029e07bc06bc66103e213dc2788d74803b06c405581650c4206c400b8211040a186c308834909ba003400e95b90c3e1254ae696670032084c1ab86ef01d60be41778c78803b01bc0ca400d82ca06c431080170422599c00c84dd0c3618441a48265013a1f34395851f097202ac4f182e30b7e003400585c102e660742d080fb08c6035a006c1650c3618441a487cd002e137428f84b913c60b8c2df87630f1e0274102876b036202ac25f86210422599c00c816904ca1dd4395801d028209e400687ec828316841cb839f01af035c0a0925b2126039490b4141938242e407380e3214d035e06b89c12172039c071909b0306427206bc0d70282) (ReplayFast.packedGroup 6 0xbbc0018019056e2e1a019c6410cd602240ec818502fe0004b3b8945107e199c63d80331bd63774044800300320d946eb409d81122e444bc8de0806706943209677127e50fc42d831d0ee60bec0a68a55120a21a43bf80330d2e0972046c5dd0396019c86e40898232000a03bd10507e241aa03ac1a5017e2194161400f83ca072c3469110801b125c03b8075001a2e5c0008b23011a2ce40d280891732125c27d800f169a04640558b69014a269c0788429061e2e6c5ae97c7110e222426e87bd1db2129c3ff851f24b21b7c23e826a811b02245cc800f169a125c08c80ab16d202944d38b9b0f7a05da044c4970b022d740448b6900022c8c00780f11699003e24b8077001a02345cd8b9714de003a046c49702322da41828497011a2ce44e28074811b01d40008b23001a2e5c176819b17320c1424b81b513161aac5ae951311121ffc449847d124e1cec37581c9091e061a03acb9d00c301d4006c00d001f0004591400d801a2e7424b811916d2003c03040898232125a006c49700022c8c006807782322da2007c00d173a0c4c00797f31709003e0068b9d092e1f4c189816d0c3e0d145a680ab0d5602944a9926b038207ea006c4970f8e322c59c830f001a003c48b97f3170a2b7c11a966d0c3e0b1a007c00d092e322c59c81bb173602e45c2821117323a7c443882d2e5e028404f830f09b21c34c3281c11116216417681a50ee22a0c43c885f0bfa593435685571b7a2d3419a81bb12e22c2c00780fd0566231c13287f2801b125c6458b390b0219a400e800d16ba2e4c06c8b9b018226c474f8b85110a08445008b0b04c6050c075929280eb000459181f5172d01865cd80011646136417883130ee625c436d976b2c9a1c3454188870aae17f4a19882d2e5e3aa405081bf09e621e404e87a30f4a1a6c3f9864b118d012e3be801705de50bc0548327035a2e7417781ff06223ba4442888928761ffc75e8311064e06b427a81090166399c01cc327035a066c0858e79185a16b401c81a9036e1aac452873503e61b7c557403982d21c5401c4017802e081471d8201009639cc0548327035a0cfc442943b286639d419381ad033602241108b97023a5e44795967701661b7c31b8951037a1ec2025c2050402379a00bc327040202a40ff82050002005c02580751bd62ffc5b68327035a381427b831f03363804182877504423dd4415943b2866042479598852cee02cc36f8df10c6e018203ac001040a02a41008327002e012c03a8077035a29e45d9407794f22ec203ac001040a02a41008327002e1a5402540618216035c17084c901be17cc2f881b6809733046418b29035a0c4426b82ef1986273c77484f700ee221447286fb011a010200bc327040202a40ff8001002e37ac0cd81ad00962efc58e8c85191216b4215816e80970c1419381ad0eea012cc0a89088097181410081ff00c2012c60240618c0a0146215817c8097037c0d18eec802f005c41882ef285e000419381ad1959005e1f480a903fe0814001800105de20c45e48b2d06220cf44e78885111650ec4858947199213ec0998cc50b5a09dc030863715ee61740b1401586221c32007c70d2c9a17cc3558148800f55ec12f4003801e08441ca8003041e07fc00b80070a0237aa003c00f03fe04a4000820f04220e5400a8003000e05742264007801e08441ca800303fe001c000820f13ea005600184e9080e0fdc20582ef000e01f419e400f802a00040258395050e003c24b831b0792100400b84770c060bec46b86432cc100560008401002e11dc02583950c060f2400a84810b5a003c24b848b06225dac386888b0942242c33d8675082a2492025c47f001f0004200801708ee0bec3b883c9097a0054240800f045a02a40018489072a0694109848b1d3e0c3c44288871116217c416885b287e216408884d925965c2443c86ad0bfa012c13298652e5e070405080fd119d012e05484890002100400a83c900060e54109848b1d3e221442f801708ee26c424c8493189a193c23982b3041900560008015003a012c1438213021a0e52025c015001e000400e801708ee122c239807506260ce4442943b2866012c24b96f11e565e4424986df01660a7cad081e90911012e05495f1091100560258051002a0e5400184ed01d1014600a8395001e00040258201050e0144086c003002e11dc200849708e613640ee40518f8a1582025c10d002b003c11680170002084c102804b04ca0a7c00a8051091611dc20084bd091212d426c84730e1a5934ac886fb03f2155c2fe86f30d26266a025c2050002084c08d812709d619ac02580750672221442f84010912124c1e484b5035631344fe8472824f081410983e50952116428480c102e20e1c3e08205024e2644486828900a600b43a68144841b08140938421121a0514201420b8cfe551a104c12103924f32103c1e51bd1080e53b8cf080d30e7c034401b877a006a0fec5af003507c61df801a83d710bc00d41e7884e006a0f2c48d0035078e1dc801a80c7018c00d41df8786006a0edc4850035075e1d9801a83ab0eb400d41d38756006a0e8c3c70035073e1e2801a839b0f0400d41cb8b62006a0e4c5ab0035016627f8058838f1d0c1a541c5803a0ca2017c02f09f9070e67182ce8373032475141b78192130a05bc0b7002d03ce0798016836b)))) (q (q (ReplayFast.packedGroup 6 0x2040c880010c624dd4047c007018a045c01e819b0236111c000806b02c261741f3943b110a3be2040c0010c62451c94d92a907e2058404b8e3a80db001c2238117023602f401e81db0102014c064806d132a0df4000819b0c62259471d8447022e032401e811b017a031400381db010201b40c88001033618c49b2808f02c2025e3379668811f02fc889408192be03ec2c8839b251a4a6c0f190a480db4a5494d81d52149004624a83d4800f000c01e84db018a045c0cd811b017a03240008007092a004401f837306ea020402985d30b860bdc0368111080a007c3a7818307c208ba036c053033602f4223862d00da0a7c3ae859b0152023c94c406d82ca01340369797012e3ecc1fe8515011f103c8d440818006000404480c9022e046c05e803d018a001c0cd803f079a0dcc008849509b6111c0ca808f0222101426483e1018e3d540ff82a72a46059412081550101031e223949b017a13c4066816521860684bcb8185293e0dfc0639874819b02f427882a7053e031cc3a810d01220b143398de6818f0c4406e408f888e526c0cd8271041618b4a4f85eb2f2e0594153829f030a3d940fb830b29f63af43a9943b110a008c19f9874807f1254201949501f629140634011822e000c00080c9023602f401e80c5000e12542238233007a000c22380c9132a540408b81910002022408d80bd018a001c24a803f1eaa07fc0f786651d7a03b4a1d8547002100fe01e8003088e03244ca9501022e064406c82210002022408d80bd018a001c24a819b2ade097c174803f00a6037ca688111021e03b4aef8136807f0b2406c839d29360a42003c19b088e023c20d803f132a0644a808006811f100ca4a8271148a0f8413180cd031d00fe0ed8447083603acaa0800b007e2474093808f252a103c8d2408f8ec2023a093d29b0ec223ba075c19b01d64a6c13a92a481d7066c07592a704ea4ac2075c1cf214a09d485640c5822e00f408d80bd088e032400187c30b02036409384db1402031434381ff1146133c02180eb25264a5c0e790a0824f111c0648003022e160406c87c3023602f4000803d033618c4091806b256d0476854929f023a073c0ea895f25ae4a5a08ed291253e078c85440c5818a02240c282a700061f0c26d8a010222100c202841b07c2047421a85c50cc504763e184fb0e961ed439f9848818b02240c282a700061f0c27d819b000218c426d8a010d0e07140a3874b0f6a1d2416982c9027600b205fc1d5277d00f60008089022e046c01e811d05fa577c04482d1017a13c400195c7063e0c5c6f685811b1100f60938123023600f423e808905a20c7cbf7403d822e048c04480ab024e1e6c08d80c5017e07fc1518137007902fe09180891a82000c26e81170f9e0004982812301122fe463e8131017d03166a080c51b11049e0918447022e000c08d80bd01920224093858101b202ac168920f1276224a093c123011237b2091c53b023504766f58c692bbd046e064800c822f032408b800c8233019c0fe81eb2209045e29d80891bd1044e06480890002003463e834719d1044600184db2c5a147a06ec2ef01b9043693a90a7030249ea074c00101d1042e9f19409039a4fda084c60b177d03f627c95ed1b363c4206bc0d726d10376b02815e81af437c0f193528193045c001402fa0da45fc8c7802f22e102660e587392ed500de2a48113006d021612881a880d702240008deb0026320c301822b1c75006e288815b01564b5cae6806b010a019c00d89c10002026406e82110126181428e93ce8133056c0e7851d0131021603595cd25ae14440ad80770192073428e8084819357341bc8575008a441c83381c100020372035c0ab0a2257341bc852f0192035c049821325ae1a3c2b8837b001615d40ad8211040a27044958067150a024416282ab056a0fc40e9806b0922257c83240d78242443c00d80e103ae4a949eb987727750326ae692d70a2201dc03389c10422024c09093de813346049f683f1279901ae04281e500ee0734885814f21b201141428281221a0b14035407780ee446a042d1030dda444a00dc0e7003607440ef924925ae494a027d2d7009e02149d081df21e502160c4801b221d013e9eb93a903c6446201dc0c90006045c08c851b0a32488c01d829f053a013c07d81390b22035c33585db0ac6528c04280f922324f5c9d4802f27f5021604c8e8b040e003473c80851ced02660f28e8a8077000c28d92230a32046426d80c9095e12c496b83790aea2a3c97498290ae2014c14f829d0076008caff9634807703e401d8099050a2bba07cc1e5185103a6bf98caa807730746218c45178e00ec60040df853e28c2042c2ef0109013e25784b1009d035e25784b1027a15a40a88470809f54ec2384009809e03e419d8887110a1dc41b582670246155c356816b0fea002447f821f10f621e446085e5037e0fac30640cd8ac600b2060c1fd224102fe16880ab245502e627c849130f102a60ce80cd089e112c94940a5a2f2419c0e8917a813b003426680011932591c71d8a8d00b63904645821680fb0034546807c80c339040308a8d00b500ce0448033036200046508b911cb6378468681ff184204acaa98e5d110e066c42d886d0906358a019c003022e0224000809d00662d9c5908b8d015202945c740a9863a27d2052c08916ce) (q (ReplayFast.packedGroup 6 0x814247847d019200ac177800d1dd22214444943b104e004405d92ed19ad00ae0018491042202241598205019200346748d890056021c0ac87c71a3a4702013c21101122fe40648211011201d4159820500060bbc02f8337110a50cc01387c7006f02f4871937103aa073c9b195b12701006e102821100061244247847d01920224196801b005f01d428b82ef0f3e00b619c88852866009e61695f115fe266402d8bdc8037019c00d81cb004e00ae04481131bd9009e06482ef0f3e43a419e8a81013e222c44486df10b2209c3ff818d031603bc39d812f02ae02cc35594fb155d006e04480011bd20bbc73c801b1446193c62b401b9cf225b468a4005800614740018001005e009c31884dd1206123c24881750112001400d8057005a1194233802b056a0abc43b819300de5902015c02d08ce17cc07981b904a217a422f80af2dea073c04b4027805e006c02b80030922123c23e808904220814345868905660ad4911803b044200b4a5b846508ce56e4037829905b2117c2f480370f2a0944013802b03ce4e840f8910e806f088410882050d1200b4adc829906161a2c000957f0c6615bca7d809f006e4e8488781f127bd00de011803705de43a40e781e3275500de108808900d900be00d8057005e000c248808f006e067c016846708ca064c0448063055e1474a49406389ba01bc28e9490806f1df4044800305660ad4a4987d3002e0612017c0630036015c04780030922123c04480010a3a02fc1599223005e37ac4ef8c7c805f000c28e847d019200dc102879f05de0cdc443943f000603a426a870d005e5bbc1f98ef2817f018c0478001042201cc29e8f05194d01ce0448de680c7000c0478e3b0112084424782050192000403185a329ca37544918c9905de0cdc60b888b00ce2164708818c80c7000c0478e3b042212442478027982e38f403381cb06b1006e0478003091e4b5c20d837b06f2002c297801b1c7608441028179182e1474011401b8006123c1bc95cd00ae006c20d92e9045a14bc2a6837b004e002c96b808f017e030402280c500ce018c070813f1086521447b80c7032e01cc8bd40c780e64514233917280e7047c03980a10fd1031628e910e8183000c24780c1039e074ca55906507e243ea060c003091e01dc0ea80e10a3a030423393c6818345241f892ae817f000c247851d24b202fc0e7914307e2498205fd05d07e2425200dc003091e023c2488089056a084400d848f06f215c497484910a3214744ac80d124d9015e0478003091e02fc96b92e906f60de4ae6800b0a5e031402b80c721b223bc0eb80c0818f073c83183f121bd031671d8211040a05e40a28c16817f000c24780be8183119c9ab40a9a92a17a40d3408f800614740018491011219ac04781850152067c0608527019d0306335808f0006123c04481850152067c05e40bf8a3a02f6871935503c64dc2054c00309220224335808f030a05fc03a848f03921474900912127be078c0ea93ab278e119c20a802b282256dc7af4097805a119c04b80e12496078c9294097a53a078c947408f80061244047851d0005023e3358003091e07fc2ee808f00ea07240f593de811f000c247851d00ce030201bc0010bba00dc26b8e7513b2329a01bc3e90002000c090808f006e01d2047c06703fa4412040c089085637540448de90b5a02246f68003091e13e426d80892c962b3c31f871f016617cc00f84031b1211d41b9871d02cd00de335808125ae05d410c8036810304840e483f9041101d60648089000201d46008b6f190a08440ff82031c0101d603a8211185101d603a8081011e000465f870f1a59023e0648b1304222eba040c20503fe30f203ac0c9000201d45958bc703fe25e462b407580ea046c1768ee909ea1c3c442943b29f22fcc0ff8cde80eb001c064800100ea30c45d18cb103fe1c3c68f407580ea000c04092230f7a032443e8001011e2cac4fa8bb4811f0cfc442943b0002023c9768c56811f1c3c68a4081819200040408b2b03ea2eda040c0010102315c3338cc681030cfc442943b03ea4bb469a4075800207fc5e3807503ea311203ac00103fe2f1c0648b130006488c3de812b188501b66028211011200045df8205179a03241a38b04800f048c003403d97a6305c61589b11785001e08d8007040a08440448001000600f463e8ded09f61f1c6748bf92fe2021c86a883d0c6e218c4b7826f1b1100f608d80bd000e0814044800118fa01d46744007823614ec003401180ce03ba003c001002202246f580bd09e2001c0648de718fa180c46b892d126a50ec4858ebd020e14ac0ff82bb17f100460448123002237b4064800d2eb2001a008c11b017a13c40918007019202240018011060a06d40d6898b0d560c2c75e883b0ffe2bec6c440118f7a121c395844700223b6436f81991a8100461578238800f023c08b800300221254000803d0336001c318811b017a111c064811d132a06441bd80d680230204001806d000e031408b803d023603240448001011e066c318822d017a13c42238055002242a47a180e7250e4864153829f049a0944124823d030a49dc95981ed03b2157c93e8103030204b4c3a4011932a0644008805d2aa2025c07d9561282e097a04bc3cd2d5900464ca801100a6159c1c04081888e045c064803d023602f40cd80c5000e) (ReplayFast.packedGroup 6 0x9427a847526de025405982af0076009a014c0532a96440c8f59179279a022c0f98047005207242d281d9265257cc034402b8006000400280150022006c27c80090112005c3ef80190062014c01983fb07c60f8426481eb06ea0dccbc4839100b214dc0c7802508ea08a404a80b30c6a00e4337867300564dcc9f7824b01b6022a015c0750192003427a803b281e00ac88e403b8112022c06d81ff05d223945fc403980a601d4044804900760acc0ff808b0072444c398911a80775a5c9be403980564fd433893ec8057039c398802a80671ddc20284cb13a617cc105862d05ae02bc3db846f006607ac1ba83911f6500ce80280e51e7500c63bb85670a4e11c43d48f210a6e0f8426597031f4d006e07d80a9080500660448011002a1f7c00480050002000c0bf8185035e06cc00d80192abe54f407d401982fe3d5400c401b82fe010c08c401982fe0dd41b980590bae0acc07e90c2802f000c008801500120014000872b003a005c00c8031003600fa018c42b019202240188037006626ac6f58b6705fa0ffa01bc089000201ac0b097df285d00c6215863f0cde00ca00dc0030002004400e80050012005400b8019003613e4202881106ea0dcc1f0870108e211d41e6838f072202cc018818f004a08a43a9807a8037007427c863104e252bc01f856d07f60dd417b862d09963ecc1c897028033000c000800500120054008801709f2006c00c85f30c6209c401f809b0ada0fec17b84cb200a02bc0738f268033000c27c8005002a006c05980010012004400e8017006e1d743a18471079a557c00c9368806f000c27c8005002a006c05980010012004400e801701f65e24018809b004d00c632f85ed2d86101400c8054804f034caa580e724a649543369256802f13e400b81eb003657e402e80fb2956225413880d32a96039c0e8809b24a5006e3a3804c803303240448001043601ac0b0817b2fbe59a43ce88e4802f007427c80b908e2071c0294011803200140018011002a1f3c19f88890ffe2214a1d800900020bbca1787bd019202240068cad14ee13d447294f91a3202cc6db81ff007202ac00b40198032000c00a87bd0f9e00240648089001a37b408981ff17f216b40b7808103d5006600180150f7a1f3c00480891bd20bbca178e788023004426b8003002a1ef400480890002009c6ea40118022006c00c8011003600040048003002a1ef4013cc9903ea390200dc0010192002400180150f7a181400d800d128e32b200dc0090c0a00040448c7c8023006c008801981123752008c01b000600543de87cf09ba1dd4004800509f202240008027002210ac018871306d20f5407d8019204201347d385e9297100c645888ab106a24240288124804f002400280270856441c9b480e724aa0214055402788564f3a00dc003002a1ef4004800501920bbc00d833f1116242ca178e41085619dca17833f110e20b401d910700624f3a00dc003002a1f3c19f888b1216221c416800105de1ef426e87750012001427c890328aa52bc00d80b3004e03fc06482ef285e00ec01b91eb083e2394006403b885610542088925172100de19f888b12162214a1d80c9011200dc33d800d06221054082403781ce19c488587330269009e33a85a301f6014c04d856d08d618bc2f484cb015e3cbc07390228037000c00a87bd0002240c3e78005295e1e34a2a8009003602ac013804d007600dc4789288806f000402680030f7a1f3c3388173046e07fc01b403ba6ee10548e84027802208f428580188037000c00a87bd0002240ca57878d0f9e5154002801105de00240448165029e0cfc00c94170036014c1c1802703fe00ec02b805b0ce2497407092aa80b7496c07092a680af108c3389114807700240028035028200de21584ee806b221c416803181ce03fa013c2610569006e0cf8236803303ec4658236802b0024002800309f23b5400d84cd09ba032404480010c6200546f58019224e4fec07280e7270e4adc93580ad2cd6008604d9307268a449c0c080c327cd0066177821b1dd2221c4168101195601e471f40158002022400c80c9000200340108014803700147098002803318c40098034801302246f382ef0192002400e8003003200347748885110e50eca19882d156639d4739877309ee5c4cbc896592cee13642988ea9016a00c403f4009800a00240648089015635a40068de705ea162c27a81ff11ca005e15a80e2801300dc7388089030a01cc1778009019200344c98db08013032419f8887105a0004177822d000e099400b800d194e5cbc754831109ea00c40508071124a00244724011ab9a05d407d4005800a023c00184910112006c01d8027030a379c1598c2705de08841938e710006123c0e58067011e11f40648001001a329c77483111116222442c8827031600440ab80b305321b7c04c403b800a023c001848f092200ec013c1ff004d00ee613808d1ce1009e0478005004d00de0ff8027819202242c6401b800a023c0018491091e032404480ab0126006c0ff8027055e0f7c28e92230cca00ac01b80a724ad00de0e7906f082a425a015d253233a10549314027a47a42340f181d5039e48e491d85272481006e04485dd056a490491e81cf211900160018491091e00141088089056a000c28e8036800b000c2488005091e02dc00d80270006))) (q (ReplayFast.packedGroup 5 0x51403a801303ca4dd2007c00f002200140018009022a081410880c90112000400a801d0fb2173407d80531eaa56e4011814b007a04246f54015802200140018009022a081406480890002005400f802100ca03a2010c0110012081406480010c160cfc442943b001a4bb4627401f8012001400181150002022400880151c7e38f40648009040a248c002800309f2027428f87c700c100566f58c7d0c163752007c005001e013c00a401b839e016a00ac009002217cc007868f000a03ec1bd800b112a014a007c0090422081400180050d1a014cadc800101f63d5434287d9002217cc009806702a60b1485c800f039a433403b911d03c23422009c0090422081400180050d1a1a143ec800100ea079407b80150036073c009907c803710548fb401580a656e407d8f55014a4ca402291eb03c207045dd4011800a000c27c8009022a081410880c901120004008851f12d21a2c3e3868d01f6014c7aa95b9012200ba008c0030a3600540084019882a447200ac00904220814002868900a656e407d94170046000c0048005022a08440008014802f10540a0401598562f0c4ef8c168027105488140118006146c00293fb0012081404480010022375463e84a519d1004600482050192004400e879f0002001400182ef099a045410883370026094c00a8035220e06240e690ed25ae446a00ac5cd01f6505c048803c80274da486f80e701ca077c92192870b9a026c07d40118006146c0028009040a08440449127270e039c07282b504a649ac95b824d0041002600180150a36004400a80050112000400180170882004c00d801f0be6082c00c801d001237ac17e80c901121364b848aa9125a37b405080a300820032004c0110012032400082ef001a50bc1888cad13ea39ea00cc011002a002404487df15ee00640648001001a13d4188812d18de27d46da4019819202246f5800d1b1213d4b84883729f1004e00080110c6200540048005003210ac009801d006e4f3c88380e726d249543ae952b01f500660088009019202246ea833f00fa38fa00bc011002a022400b87df0032004c6ea8011002a002400280c900020bbc19f8c99110a221ca1d943f004e235c5c7402789ea2394a7c80b301062bdc5378daa802700040088631011200543ef8009000a0324013842b1bd6004c17e8919279e441c8f7863701ce039420e8af724aa4a7cb0f93b6804f10ac064800105de0cfc443882d287e51cc24e8b2d112213d404f88e50166053a00cc0030002001400a80110036022400b87df001213e4064801900ea00c4029803309920f841f183fb005600a40f2837506e60e4400680590a6e) (q (ReplayFast.packedGroup 4 0x24005811b194639846b2812b01e239946d680b10b02061c731400b819200340048005000e39840078311001600040648007000a000c008801319465fcc7318e371cca012c0c38dad0aca399a009c19b1cc9002e00380051a1e0224004818502fe003c0648005000e28340008003002601d4651800b13ea00347328667030e399a009c005000e0024730819b001e03240028007141a0004732801193ea328a004c009001f001c00280891bc500261028008801700140038e608013001400380c9067e0354442400581920224000800309f200140048211040a045400784db17d63b54605868b0d1a1014408840300a6132426383e12a4656e400596bf06e65e241c8818f01ea009419982b303865ef40a282e900ea00b428b400b8006002400284f9001e3b5434680530d1604546058211011200441598015001652ac38e9805002e01d400980f90216012439693ec802f002410882050006001427c800f1daa1a3402995b900021a2c2018f550d0a019c85c8153058a073400c4015800a000c27c8009001e302c108808900220acc1028ed50d1a014cadc80010d16100c7aa84db10221a14af180cb0a5e52acbcb814f002a004c033801702a5005604880f90036444a008c00904220814001800509f2003c76a868d00a656e434584031816) (ReplayFast.packedGroup 0 0x28007019202240008003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37699 : (runProg 6 (evenMask 217) (s37699,get4 s37699 0) p37699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h42 h64 h72 h76 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37699 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R Z6599 u64 64),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4410,(R (R Z7162 u64 64) u71 71),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5370,(R Z7829 u64 64),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2748,Z5747,Z2748,Z2748⟩⟩,⟨⟨(R u39 Z316 39),Z3596,(R (R Z6743 u68 68) u71 71),(R u39 Z316 39)⟩,⟨Z1394,Z4576,(R (R Z7345 u28 28) u104 104),Z1394⟩,⟨(R u12 Z2249 12),Z5459,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2871,Z5855,Z2871,Z2871⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3813,(R (R Z6855 u64 64) u68 68),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5195,(R Z7556 u64 64),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R (R Z5552 u42 42) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3028,(R Z6134 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z992,Z4238,(R Z7016 u70 70),Z992⟩,⟨(R Z1763 u106 106),Z5275,(R (R Z7722 u28 28) u64 64),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),Z5648,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3181 u64 64),Z6416,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z6634,(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),(R (R Z4486 u42 42) u106 106),Z7205,(R u93 Z1281 93)⟩,⟨(R u39 Z1998 39),Z5389,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2775,Z5774,Z2775,Z2775⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3644,(R Z6770 u68 68),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1446,Z4618,(R Z7374 u104 104),Z1446⟩,⟨(R u45 Z2297 45),Z5480,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2928 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3857,(R (R Z6873 u64 64) u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5213,(R Z7597 u104 104),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5575,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3047,(R Z6190 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R Z1039 u68 68),Z4276,(R Z7059 u71 71),(R Z1039 u68 68)⟩,⟨Z1819,Z5299,(R (R Z7747 u64 64) u104 104),Z1819⟩,⟨Z2626,(R (R Z5673 u42 42) u106 106),Z2626,Z2626⟩,⟨(R Z3233 u64 64),(R Z6496 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,Z6684,(R u65 Z71 65)⟩,⟨Z1341,Z4520,(R Z7242 u28 28),Z1341⟩,⟨(R u109 Z2122 109),Z5414,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,(R (R Z5801 u42 42) u106 106),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z522 12),Z3697,(R (R Z6805 u64 64) u68 68),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R (R Z4666 u42 42) u106 106),Z7494,(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z5504,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2971 u42 42),(R Z6002 u68 68),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z908,Z3883,(R Z6910 u70 70),Z908⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5232,Z7623,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z5601 u42 42) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3082,Z6274,Z3082,Z3082⟩⟩,⟨⟨Z1114,Z4324,(R (R Z7096 u28 28) u71 71),Z1114⟩,⟨Z1835,Z5318,Z7778,Z1835⟩,⟨Z2660,Z5700,Z2660,Z2660⟩,⟨Z3295,(R Z6528 u28 28),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3538,(R (R Z6718 u68 68) u70 70),(R (R Z139 u68 68) u71 71)⟩,⟨Z1358,Z4548,Z7278,Z1358⟩,⟨Z2219,(R (R Z5436 u42 42) u106 106),Z2219,Z2219⟩,⟨Z2835,(R (R Z5839 u42 42) u106 106),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),Z3760,(R (R Z6835 u28 28) u68 68),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z4696,Z7533,(R u93 Z1496 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5530,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3002,(R Z6052 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z954,Z4206,(R (R Z6970 u64 64) u70 70),Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R Z7702 u28 28),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z5623,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3098,Z6378,Z3098,Z3098⟩⟩,⟨⟨Z1167,Z4362,(R Z7138 u71 71),Z1167⟩,⟨(R u109 Z1905 109),Z5343,(R Z7808 u104 104),(R u109 Z1905 109)⟩,⟨Z2681,Z5724,Z2681,Z2681⟩,⟨Z3313,(R Z6566 u64 64),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z6608 u104 104),(R u1 Z18 1)⟩,⟨(R u88 Z1240 88),Z4426,(R (R Z7169 u64 64) u71 71),(R u88 Z1240 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5375 u42 42) u106 106),Z7834,(R (R Z1976 u70 70) u104 104)⟩,⟨Z2752,Z5751,Z2752,Z2752⟩⟩,⟨⟨(R Z321 u8 8),Z3616,(R Z6750 u68 68),(R Z321 u8 8)⟩,⟨Z1402,Z4587,(R Z7349 u28 28),Z1402⟩,⟨(R u12 Z2260 12),Z5463,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u88 Z2879 88),Z5861,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3827,(R (R Z6859 u68 68) u104 104),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),Z5199,(R Z7563 u64 64),(R Z1552 u78 78)⟩,⟨(R Z2457 u16 16),Z5556,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3032,(R Z6146 u71 71),Z3032,Z3032⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4243,(R Z7023 u70 70),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u39 Z1783 39),Z5280,(R (R Z7729 u28 28) u64 64),(R u39 Z1783 39)⟩,⟨(R u49 Z2590 49),(R (R Z5656 u42 42) u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3196,Z6424,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R Z6652 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1299 93),Z4494,Z7211,(R u93 Z1299 93)⟩,⟨(R u39 Z2032 39),(R (R Z5400 u42 42) u106 106),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2780,Z5781,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3656,(R Z6774 u68 68),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1457,(R (R Z4652 u42 42) u106 106),Z7378,Z1457⟩,⟨(R u45 Z2303 45),(R (R Z5491 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2942,(R Z5974 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3866,(R (R Z6880 u64 64) u68 68),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5218,(R Z7605 u104 104),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5579,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3051,(R Z6204 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4287 u42 42) u106 106),(R (R Z7067 u64 64) u71 71),(R u29 Z1056 29)⟩,⟨Z1823,Z5303,(R Z7753 u64 64),Z1823⟩,⟨Z2640,Z5677,Z2640,Z2640⟩,⟨Z3242,(R (R Z6504 u28 28) u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,Z6692,(R u1 Z90 1)⟩,⟨Z1345,(R (R Z4528 u42 42) u106 106),(R Z7249 u104 104),Z1345⟩,⟨Z2191,Z5419,Z2191,Z2191⟩,⟨(R u39 Z2803 39),Z5805,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z551,Z3716,(R (R Z6810 u68 68) u104 104),Z551⟩,⟨(R u93 Z1484 93),(R (R Z4671 u42 42) u106 106),(R Z7513 u28 28),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z5508,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2979,(R Z6010 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z927,Z3907,(R Z6926 u70 70),Z927⟩,⟨(R u88 Z1643 88),Z5237,(R Z7631 u64 64),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),Z5606,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3086,Z6286,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z1122 88),Z4329,(R Z7101 u71 71),(R u88 Z1122 88)⟩,⟨Z1839,Z5325,Z7789,Z1839⟩,⟨Z2668,(R (R Z5710 u42 42) u106 106),Z2668,Z2668⟩,⟨Z3299,Z6536,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3559,(R (R Z6724 u68 68) u70 70),(R Z164 u8 8)⟩,⟨Z1378,Z4555,Z7285,Z1378⟩,⟨Z2225,Z5441,Z2225,Z2225⟩,⟨(R Z2839 u103 103),(R (R Z5843 u42 42) u106 106),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3764,(R Z6841 u68 68),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1500,Z4712,(R Z7539 u104 104),Z1500⟩,⟨(R u45 Z2385 45),(R (R Z5535 u42 42) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3006,(R (R Z6070 u70 70) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z962,Z4216,(R (R Z6987 u28 28) u70 70),Z962⟩,⟨Z1712,(R (R Z5261 u42 42) u106 106),(R (R Z7707 u28 28) u104 104),Z1712⟩,⟨(R u113 Z2552 113),(R (R Z5634 u42 42) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3102,Z6386,Z3102,Z3102⟩⟩,⟨⟨(R Z1172 u24 24),Z4377,(R (R Z7144 u64 64) u71 71),(R Z1172 u24 24)⟩,⟨Z1924,Z5352,(R (R Z7814 u64 64) u104 104),Z1924⟩,⟨(R u113 Z2713 113),(R (R Z5735 u42 42) u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3317,(R Z6572 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R Z6616 u104 104),(R u65 Z22 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4446,Z7178,(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u39 Z1985 39),Z5379,(R Z7839 u64 64),(R u39 Z1985 39)⟩,⟨Z2762,Z5757,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z415 1),Z3620,(R (R Z6756 u68 68) u104 104),(R u1 Z415 1)⟩,⟨Z1408,(R (R Z4595 u42 42) u106 106),Z7357,Z1408⟩,⟨Z2274,Z5468,Z2274,Z2274⟩,⟨Z2893,Z5866,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z757 80),Z3843,(R Z6863 u68 68),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),Z5204,(R Z7581 u28 28),(R u29 Z1556 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5567 u42 42) u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3037,(R Z6156 u71 71),Z3037,Z3037⟩⟩,⟨⟨Z1019,Z4250,(R (R Z7033 u64 64) u70 70),Z1019⟩,⟨Z1800,Z5284,Z7734,Z1800⟩,⟨(R u113 Z2604 113),Z5661,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3205,Z6432,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z6660,(R u1 Z40 1)⟩,⟨Z1327,Z4507,Z7220,Z1327⟩,⟨(R u39 Z2038 39),Z5405,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2784,Z5786,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3679,(R (R Z6795 u28 28) u68 68),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1463 u76 76),(R (R Z4656 u42 42) u106 106),(R Z7387 u64 64),(R Z1463 u76 76)⟩,⟨(R u109 Z2314 109),Z5496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2953,(R (R Z5986 u28 28) u68 68),Z2953,Z2953⟩⟩,⟨⟨Z894,Z3875,(R (R (R Z6893 u70 70) u71 71) u104 104),Z894⟩,⟨(R u93 Z1595 93),Z5223,(R Z7609 u104 104),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z5583,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3060,(R Z6232 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u93 Z1077 93),Z4298,(R Z7086 u71 71),(R u93 Z1077 93)⟩,⟨Z1827,Z5308,(R Z7762 u64 64),Z1827⟩,⟨Z2648,(R (R Z5689 u42 42) u106 106),Z2648,Z2648⟩,⟨Z3259,(R Z6512 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z6699 u64 64),(R u1 Z100 1)⟩,⟨Z1349,Z4533,(R Z7265 u104 104),Z1349⟩,⟨Z2203,Z5425,Z2203,Z2203⟩,⟨Z2815,Z5810,Z2815,Z2815⟩⟩,⟨⟨Z557,Z3724,(R Z6814 u68 68),Z557⟩,⟨(R u93 Z1488 93),Z4678,(R Z7517 u28 28),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2990,(R Z6018 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z932,Z4190,(R (R Z6951 u70 70) u104 104),Z932⟩,⟨(R u88 Z1650 88),Z5242,(R Z7691 u28 28),(R u88 Z1650 88)⟩,⟨(R u49 Z2524 49),Z5612,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3090,(R Z6358 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4343 u42 42) u106 106),(R (R Z7121 u28 28) u71 71),(R u88 Z1134 88)⟩,⟨Z1858,Z5331,(R Z7799 u104 104),Z1858⟩,⟨Z2673,Z5714,Z2673,Z2673⟩,⟨Z3303,Z6544,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3572,(R (R Z6734 u68 68) u71 71),(R u14 Z255 14)⟩,⟨(R Z1383 u28 28),(R (R Z4563 u42 42) u106 106),Z7311,(R Z1383 u28 28)⟩,⟨Z2236,Z5449,Z2236,Z2236⟩,⟨Z2846,(R (R Z5847 u42 42) u106 106),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3773,(R Z6845 u68 68),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),Z4718,(R Z7543 u104 104),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z5539,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3015,(R Z6084 u70 70),Z3015,Z3015⟩⟩,⟨⟨Z980,(R (R Z4225 u42 42) u106 106),(R (R Z7000 u64 64) u70 70),Z980⟩,⟨(R Z1737 u42 42),Z5266,(R (R (R Z7711 u28 28) u64 64) u104 104),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),Z5639,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6394,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1179 88),Z4386,(R (R Z7148 u71 71) u104 104),(R u88 Z1179 88)⟩,⟨Z1940,Z5358,Z7820,Z1940⟩,⟨Z2731,Z5739,Z2731,Z2731⟩,⟨Z3321,Z6580,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R (R Z6627 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z4467,Z7183,(R u29 Z1255 29)⟩,⟨(R u39 Z1993 39),Z5384,(R Z7845 u64 64),(R u39 Z1993 39)⟩,⟨Z2770,(R (R Z5770 u42 42) u106 106),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R (R Z6763 u64 64) u68 68),(R u65 Z446 65)⟩,⟨Z1412,Z4608,(R Z7369 u64 64),Z1412⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5474 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u49 Z2907 49),Z5871,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3850,(R (R Z6868 u64 64) u68 68),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1566 29),Z5208,(R (R Z7587 u28 28) u64 64),(R u29 Z1566 29)⟩,⟨(R u80 Z2474 80),(R (R Z5571 u42 42) u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3043,(R (R Z6168 u64 64) u71 71),Z3043,Z3043⟩⟩,⟨⟨(R u88 Z1026 88),Z4257,(R (R Z7042 u28 28) u71 71),(R u88 Z1026 88)⟩,⟨(R Z1814 u103 103),(R (R Z5295 u42 42) u106 106),(R Z7742 u104 104),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z5667,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3209,Z6444,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z6674,(R u1 Z44 1)⟩,⟨(R Z1333 u28 28),Z4515,(R Z7238 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2056 u8 8),Z5410,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u39 Z2790 39),(R (R Z5797 u42 42) u106 106),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u12 Z517 12),Z3688,(R Z6799 u68 68),(R u12 Z517 12)⟩,⟨(R u29 Z1469 29),(R (R Z4660 u42 42) u106 106),(R Z7490 u28 28),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z5500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2967 u42 42),(R Z5994 u68 68),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z904,Z3879,(R Z6901 u70 70),Z904⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5228 u42 42) u106 106),(R Z7617 u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z5587,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6254,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1091,Z4310,(R Z7090 u71 71),Z1091⟩,⟨Z1831,Z5312,(R Z7774 u104 104),Z1831⟩,⟨Z2652,Z5693,Z2652,Z2652⟩,⟨Z3291,(R Z6520 u28 28),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,(R Z6712 u64 64),(R u1 Z104 1)⟩,⟨Z1354,Z4540,(R (R Z7271 u64 64) u104 104),Z1354⟩,⟨Z2211,Z5429,Z2211,Z2211⟩,⟨Z2822,Z5814,Z2822,Z2822⟩⟩,⟨⟨(R Z561 u76 76),Z3741,(R (R (R Z6831 u28 28) u68 68) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z4687,Z7525,(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5526,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z2996 u106 106),(R (R Z6026 u64 64) u68 68),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z941,Z4198,(R (R Z6960 u28 28) u70 70),Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5248,(R Z7698 u28 28),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5619,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3094,Z6368,Z3094,Z3094⟩⟩,⟨⟨Z1148,Z4350,(R Z7128 u71 71),Z1148⟩,⟨(R Z1868 u68 68),Z5336,(R Z7803 u104 104),(R Z1868 u68 68)⟩,⟨Z2677,Z5720,Z2677,Z2677⟩,⟨Z3307,Z6554,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3589,(R (R Z6739 u68 68) u71 71),(R u14 Z267 14)⟩,⟨Z1388,Z4568,Z7325,Z1388⟩,⟨Z2240,Z5454,Z2240,Z2240⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z5851 u42 42) u106 106),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z689 14),Z3797,(R Z6850 u68 68),(R u14 Z689 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4730,Z7548,(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),Z5546,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3019,(R Z6120 u71 71),Z3019,Z3019⟩⟩,⟨⟨Z985,Z4230,(R (R Z7009 u70 70) u104 104),Z985⟩,⟨(R Z1759 u106 106),Z5271,(R Z7716 u28 28),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),Z5644,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6406 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1228 88),Z4398,(R Z7154 u71 71),(R u88 Z1228 88)⟩,⟨Z1948,(R (R Z5366 u42 42) u106 106),Z7825,Z1948⟩,⟨Z2738,Z5743,Z2738,Z2738⟩,⟨Z3327,Z6588,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z6600 u64 64),(R u1 Z8 1)⟩,⟨(R u88 Z1236 88),Z4414,(R Z7165 u71 71),(R u88 Z1236 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5371,(R Z7831 u64 64),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2749,Z5748,Z2749,Z2749⟩⟩,⟨⟨(R u39 Z318 39),Z3613,(R (R Z6744 u68 68) u71 71),(R u39 Z318 39)⟩,⟨Z1395,Z4582,(R Z7346 u28 28),Z1395⟩,⟨Z2250,Z5460,Z2250,Z2250⟩,⟨(R u88 Z2873 88),Z5856,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z724,Z3816,(R (R Z6856 u68 68) u104 104),Z724⟩,⟨(R u93 Z1531 93),Z5196,Z7557,(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z5553,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3029,(R Z6136 u71 71),Z3029,Z3029⟩⟩,⟨⟨Z993,Z4239,(R Z7017 u70 70),Z993⟩,⟨Z1765,Z5276,(R Z7723 u28 28),Z1765⟩,⟨(R u49 Z2587 49),Z5649,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3182 u64 64),(R Z6418 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z6638,(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),(R (R Z4487 u42 42) u106 106),(R Z7207 u104 104),(R u93 Z1286 93)⟩,⟨(R u39 Z1999 39),(R (R Z5397 u42 42) u106 106),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2777,Z5776,Z2777,Z2777⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3647,(R (R Z6771 u68 68) u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1448,Z4620,(R Z7375 u104 104),Z1448⟩,⟨(R u45 Z2298 45),(R (R Z5488 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2933 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3860,(R Z6874 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5215 u42 42) u106 106),Z7599,(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z5576,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3048,(R Z6191 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z1042,Z4278,(R (R Z7060 u71 71) u104 104),Z1042⟩,⟨Z1820,Z5300,Z7748,Z1820⟩,⟨Z2628,Z5674,Z2628,Z2628⟩,⟨(R Z3234 u64 64),(R Z6498 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3488,(R Z6686 u64 64),(R (R Z87 u68 68) u70 70)⟩,⟨Z1342,(R (R Z4525 u42 42) u106 106),(R Z7243 u28 28),Z1342⟩,⟨(R u109 Z2128 109),Z5415,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2797 39),Z5802,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z524,Z3703,(R (R Z6807 u28 28) u68 68),Z524⟩,⟨(R u29 Z1476 29),(R (R Z4667 u42 42) u106 106),Z7496,(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z5505,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2972 u42 42),(R Z6004 u68 68),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z920,Z3884,(R Z6911 u70 70),Z920⟩,⟨(R u88 Z1637 88),Z5233,Z7625,(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),Z5602,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3083,Z6276,Z3083,Z3083⟩⟩,⟨⟨(R Z1116 u24 24),Z4325,(R Z7097 u71 71),(R Z1116 u24 24)⟩,⟨Z1836,(R (R Z5320 u42 42) u106 106),(R Z7781 u64 64),Z1836⟩,⟨Z2662,Z5701,Z2662,Z2662⟩,⟨Z3296,(R (R Z6530 u28 28) u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3540,(R (R (R Z6720 u28 28) u68 68) u70 70),(R u12 Z150 12)⟩,⟨Z1359,Z4550,Z7279,Z1359⟩,⟨Z2220,Z5437,Z2220,Z2220⟩,⟨(R Z2836 u103 103),(R (R Z5840 u42 42) u106 106),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),Z3761,(R (R (R Z6838 u28 28) u64 64) u68 68),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z4702,Z7535,(R u93 Z1497 93)⟩,⟨Z2382,Z5531,Z2382,Z2382⟩,⟨Z3003,(R (R Z6060 u28 28) u70 70),Z3003,Z3003⟩⟩,⟨⟨Z957,Z4210,(R (R Z6982 u28 28) u70 70),Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5257,(R (R Z7704 u28 28) u64 64),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z5624,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3099,Z6380,Z3099,Z3099⟩⟩,⟨⟨(R Z1169 u24 24),Z4364,(R Z7139 u71 71),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5345 u42 42) u106 106),(R Z7809 u104 104),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z5732 u42 42) u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3314,(R Z6567 u64 64),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z6610 u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4436,Z7174,(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z1980 39),Z5376,Z7835,(R u39 Z1980 39)⟩,⟨Z2754,Z5752,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3617,(R Z6751 u68 68),Z406⟩,⟨Z1403,Z4588,(R (R Z7352 u28 28) u64 64),Z1403⟩,⟨(R u12 Z2261 12),Z5464,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u88 Z2881 88),Z5863,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3829,(R (R Z6860 u68 68) u104 104),(R (R Z748 u13 13) u16 16)⟩,⟨Z1553,(R (R Z5201 u42 42) u106 106),(R Z7578 u28 28),Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),Z5557,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3033,(R Z6148 u71 71),Z3033,Z3033⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4246,(R Z7027 u70 70),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u39 Z1784 39),Z5281,(R (R Z7731 u28 28) u64 64),(R u39 Z1784 39)⟩,⟨(R u49 Z2591 49),Z5658,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3198,Z6426,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z6654,(R u1 Z37 1)⟩,⟨Z1304,Z4498,(R Z7214 u64 64),Z1304⟩,⟨(R u39 Z2033 39),(R (R Z5401 u42 42) u106 106),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2781,Z5782,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3672,(R Z6775 u68 68),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1460 u76 76),(R (R Z4653 u42 42) u106 106),Z7379,(R Z1460 u76 76)⟩,⟨(R u45 Z2307 45),(R (R Z5492 u42 42) u106 106),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2946,(R Z5976 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3868,(R (R Z6887 u70 70) u71 71),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5219,(R Z7606 u104 104),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),Z5580,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3052,Z6206,Z3052,Z3052⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4288 u42 42) u106 106),(R Z7082 u71 71),(R u29 Z1057 29)⟩,⟨Z1824,Z5305,(R Z7758 u64 64),Z1824⟩,⟨Z2645,Z5678,Z2645,Z2645⟩,⟨Z3245,(R Z6506 u28 28),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6694,(R u1 Z91 1)⟩,⟨Z1346,Z4530,Z7251,Z1346⟩,⟨Z2197,Z5420,Z2197,Z2197⟩,⟨(R u39 Z2804 39),Z5807,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z554,Z3718,(R Z6811 u68 68),Z554⟩,⟨(R u93 Z1485 93),(R (R Z4672 u42 42) u106 106),(R (R Z7514 u28 28) u104 104),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5510,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2983,(R Z6012 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z929,Z3919,(R Z6946 u70 70),Z929⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5238,(R Z7632 u64 64),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2521 113),Z5607,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3087,(R Z6292 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1125 88),Z4332,(R Z7103 u71 71),(R u88 Z1125 88)⟩,⟨Z1846,Z5327,(R Z7793 u64 64),Z1846⟩,⟨Z2669,Z5711,Z2669,Z2669⟩,⟨Z3300,(R Z6538 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3560,(R (R Z6725 u68 68) u70 70),(R u1 Z195 1)⟩,⟨Z1380,Z4556,(R Z7286 u64 64),Z1380⟩,⟨Z2230,Z5443,Z2230,Z2230⟩,⟨Z2840,(R (R Z5844 u42 42) u106 106),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3765,(R Z6842 u68 68),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1501 29),Z4714,(R Z7540 u104 104),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z5536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3009,(R (R Z6072 u70 70) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z967,Z4217,(R (R (R Z6991 u28 28) u64 64) u70 70),Z967⟩,⟨(R Z1733 u42 42),Z5263,(R (R Z7708 u28 28) u104 104),(R Z1733 u42 42)⟩,⟨(R u113 Z2553 113),(R (R Z5635 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3103,Z6388,Z3103,Z3103⟩⟩,⟨⟨(R Z1173 u24 24),Z4378,(R (R Z7145 u71 71) u104 104),(R Z1173 u24 24)⟩,⟨Z1934,Z5353,(R Z7815 u104 104),Z1934⟩,⟨(R u113 Z2714 113),(R (R Z5736 u42 42) u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3318,Z6574,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z6620 u104 104),(R u65 Z23 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4449,Z7179,(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u39 Z1986 39),Z5380,(R Z7841 u64 64),(R u39 Z1986 39)⟩,⟨Z2763,Z5759,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z421 1),Z3632,(R Z6758 u68 68),(R u1 Z421 1)⟩,⟨Z1409,(R (R Z4596 u42 42) u106 106),(R Z7362 u104 104),Z1409⟩,⟨Z2276,Z5469,Z2276,Z2276⟩,⟨(R u49 Z2895 49),Z5867,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z776 u71 71),Z3845,(R Z6864 u68 68),(R Z776 u71 71)⟩,⟨(R u29 Z1557 29),Z5205,(R Z7582 u28 28),(R u29 Z1557 29)⟩,⟨(R u80 Z2468 80),(R (R Z5568 u42 42) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3038,(R Z6160 u71 71),Z3038,Z3038⟩⟩,⟨⟨(R u88 Z1020 88),Z4251,(R Z7037 u71 71),(R u88 Z1020 88)⟩,⟨Z1801,(R (R Z5292 u42 42) u106 106),Z7735,Z1801⟩,⟨(R u113 Z2605 113),Z5662,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3206,Z6434,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,Z6668,(R u1 Z41 1)⟩,⟨(R Z1328 u28 28),Z4510,Z7221,(R Z1328 u28 28)⟩,⟨Z2042,Z5406,Z2042,Z2042⟩,⟨Z2785,Z5787,Z2785,Z2785⟩⟩,⟨⟨Z512,Z3680,(R Z6796 u68 68),Z512⟩,⟨(R Z1464 u76 76),(R (R Z4657 u42 42) u106 106),Z7389,(R Z1464 u76 76)⟩,⟨(R u109 Z2315 109),Z5497,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2957,(R (R Z5988 u28 28) u68 68),Z2957,Z2957⟩⟩,⟨⟨Z895,Z3876,(R (R Z6895 u70 70) u71 71),Z895⟩,⟨Z1604,Z5224,(R (R Z7611 u64 64) u104 104),Z1604⟩,⟨(R u113 Z2508 113),Z5584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3066,Z6238,Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1082 93),Z4300,(R (R Z7087 u71 71) u104 104),(R u93 Z1082 93)⟩,⟨Z1828,Z5309,(R Z7769 u104 104),Z1828⟩,⟨Z2649,(R (R Z5690 u42 42) u106 106),Z2649,Z2649⟩,⟨Z3260,(R Z6514 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R Z6700 u64 64),(R u1 Z101 1)⟩,⟨Z1350,Z4534,(R Z7266 u104 104),Z1350⟩,⟨Z2205,Z5426,Z2205,Z2205⟩,⟨Z2817,Z5811,Z2817,Z2817⟩⟩,⟨⟨Z558,Z3733,(R (R Z6817 u64 64) u68 68),Z558⟩,⟨(R u93 Z1489 93),Z4679,(R (R Z7521 u28 28) u64 64),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5521,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z2993 u106 106),(R Z6020 u68 68),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z933,Z4194,(R Z6953 u70 70),Z933⟩,⟨(R u80 Z1651 80),Z5243,(R Z7692 u28 28),(R u80 Z1651 80)⟩,⟨(R u49 Z2525 49),Z5614,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3091,(R Z6360 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4344 u42 42) u106 106),(R (R Z7122 u28 28) u71 71),(R u88 Z1136 88)⟩,⟨(R Z1865 u104 104),(R (R Z5333 u42 42) u106 106),(R Z7800 u104 104),(R Z1865 u104 104)⟩,⟨Z2674,Z5716,Z2674,Z2674⟩,⟨Z3304,Z6548,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3574,(R (R Z6735 u68 68) u71 71),(R u14 Z256 14)⟩,⟨(R Z1384 u28 28),(R (R Z4564 u42 42) u106 106),(R Z7312 u104 104),(R Z1384 u28 28)⟩,⟨Z2237,Z5450,Z2237,Z2237⟩,⟨Z2852,(R (R Z5848 u42 42) u106 106),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3774,(R (R Z6847 u64 64) u68 68),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z4722,(R Z7544 u104 104),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5540,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3016,(R Z6088 u70 70),Z3016,Z3016⟩⟩,⟨⟨Z982,(R (R Z4226 u42 42) u106 106),(R (R Z7001 u70 70) u104 104),Z982⟩,⟨Z1750,Z5267,(R Z7712 u28 28),Z1750⟩,⟨(R u113 Z2557 113),Z5641,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6396,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z4393 u42 42) u106 106),(R (R Z7150 u71 71) u104 104),(R u88 Z1181 88)⟩,⟨Z1943,Z5360,(R Z7822 u64 64),Z1943⟩,⟨Z2734,Z5740,Z2734,Z2734⟩,⟨Z3323,Z6582,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R (R Z6628 u64 64) u104 104),(R u65 Z27 65)⟩,⟨(R u29 Z1266 29),Z4470,Z7184,(R u29 Z1266 29)⟩,⟨(R u39 Z1995 39),Z5385,Z7846,(R u39 Z1995 39)⟩,⟨Z2771,(R (R Z5771 u42 42) u106 106),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z3639,(R Z6765 u68 68),(R u65 Z447 65)⟩,⟨Z1440,Z4612,(R Z7370 u104 104),Z1440⟩,⟨(R (R Z2292 u76 76) u106 106),Z5475,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u49 Z2908 49),Z5872,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3854,(R Z6869 u68 68),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),Z5209,(R Z7589 u104 104),(R u29 Z1567 29)⟩,⟨(R u80 Z2477 80),Z5572,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3044,Z6170,Z3044,Z3044⟩⟩,⟨⟨(R u88 Z1028 88),Z4258,(R Z7046 u71 71),(R u88 Z1028 88)⟩,⟨Z1815,(R (R Z5296 u42 42) u106 106),(R Z7743 u104 104),Z1815⟩,⟨(R u113 Z2615 113),Z5669,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3211,(R Z6446 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z6676,(R u1 Z45 1)⟩,⟨Z1335,Z4516,(R Z7239 u28 28),Z1335⟩,⟨(R u45 Z2095 45),Z5411,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2792,(R (R Z5798 u42 42) u106 106),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z518 12),Z3690,(R Z6800 u68 68),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),(R (R Z4662 u42 42) u106 106),Z7491,(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z5501,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2968,(R Z5996 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z905,Z3880,(R Z6903 u70 70),Z905⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5229,Z7618,(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z5589,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6262 u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1095,Z4314,(R Z7091 u71 71),Z1095⟩,⟨Z1832,Z5313,(R (R Z7775 u64 64) u104 104),Z1832⟩,⟨Z2653,Z5694,Z2653,Z2653⟩,⟨Z3292,(R Z6522 u28 28),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R (R (R Z6713 u68 68) u70 70) u71 71),(R u65 Z128 65)⟩,⟨Z1355,Z4542,Z7272,Z1355⟩,⟨Z2212,Z5430,Z2212,Z2212⟩,⟨Z2828,Z5815,Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),Z3756,(R (R Z6832 u28 28) u68 68),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z4690,Z7528,(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5527,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z2997 u106 106),(R (R Z6028 u64 64) u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z942,Z4199,(R Z6961 u70 70),Z942⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5249,(R Z7699 u28 28),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5620,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3095,(R Z6370 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z1160,Z4352,(R (R Z7129 u71 71) u104 104),Z1160⟩,⟨(R (R Z1869 u68 68) u104 104),Z5337,(R Z7804 u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2678,Z5721,Z2678,Z2678⟩,⟨Z3308,Z6556,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3591,(R (R (R Z6740 u68 68) u71 71) u104 104),(R Z270 u8 8)⟩,⟨Z1389,Z4569,Z7326,Z1389⟩,⟨Z2241,Z5455,Z2241,Z2241⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z5852 u42 42) u106 106),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3799,(R Z6851 u68 68),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z4732,(R Z7551 u64 64),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z5547,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3021,(R (R Z6126 u28 28) u71 71),Z3021,Z3021⟩⟩,⟨⟨Z986,Z4231,(R (R Z7010 u70 70) u104 104),Z986⟩,⟨(R Z1760 u106 106),Z5272,(R (R Z7717 u28 28) u64 64),(R Z1760 u106 106)⟩,⟨(R u49 Z2577 49),Z5645,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6408 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1229 88),Z4399,(R (R Z7157 u64 64) u71 71),(R u88 Z1229 88)⟩,⟨Z1956,Z5367,(R Z7826 u64 64),Z1956⟩,⟨Z2742,Z5744,Z2742,Z2742⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R Z6602 u104 104),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4416,(R (R Z7166 u64 64) u71 71),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5372,(R Z7832 u64 64),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2750,Z5749,Z2750,Z2750⟩⟩,⟨⟨(R u39 Z319 39),Z3614,(R (R (R Z6747 u64 64) u68 68) u71 71),(R u39 Z319 39)⟩,⟨Z1396,Z4583,(R Z7347 u28 28),Z1396⟩,⟨(R u12 Z2251 12),Z5461,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2875 88),Z5858,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3823,(R (R Z6857 u68 68) u104 104),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5197,Z7559,(R u93 Z1533 93)⟩,⟨Z2435,Z5554,Z2435,Z2435⟩,⟨Z3030,(R (R Z6138 u71 71) u104 104),Z3030,Z3030⟩⟩,⟨⟨Z999,Z4240,(R Z7018 u70 70),Z999⟩,⟨(R u39 Z1770 39),(R (R Z5278 u42 42) u106 106),(R Z7725 u28 28),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),Z5650,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3183,(R Z6420 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z6648,(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),Z4490,Z7209,(R u93 Z1287 93)⟩,⟨(R u39 Z2001 39),(R (R Z5398 u42 42) u106 106),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2778,Z5779,Z2778,Z2778⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3649,(R Z6772 u68 68),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1452,(R (R Z4650 u42 42) u106 106),(R (R Z7376 u64 64) u104 104),Z1452⟩,⟨(R u45 Z2299 45),(R (R Z5489 u42 42) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),(R Z5962 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3861,(R Z6876 u68 68),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z5216,Z7601,(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z5577,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3049,(R Z6192 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u29 Z1044 29),Z4280,(R Z7061 u71 71),(R u29 Z1044 29)⟩,⟨Z1821,Z5301,Z7749,Z1821⟩,⟨Z2633,Z5675,Z2633,Z2633⟩,⟨(R Z3235 u64 64),(R Z6500 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z6688 u64 64),Z88⟩,⟨Z1343,(R (R Z4526 u42 42) u106 106),(R Z7244 u28 28),Z1343⟩,⟨(R Z2133 u106 106),Z5416,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u39 Z2801 39),Z5803,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z531,Z3704,(R Z6808 u68 68),Z531⟩,⟨(R u29 Z1477 29),(R (R Z4668 u42 42) u106 106),Z7497,(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z5506,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2973,(R Z6006 u68 68),Z2973,Z2973⟩⟩,⟨⟨Z924,Z3885,(R (R Z6924 u70 70) u104 104),Z924⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5234,(R Z7626 u64 64),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2517 113),Z5603,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3084,Z6278,Z3084,Z3084⟩⟩,⟨⟨(R Z1117 u24 24),Z4326,(R Z7098 u71 71),(R Z1117 u24 24)⟩,⟨Z1837,Z5322,Z7783,Z1837⟩,⟨Z2663,Z5703,Z2663,Z2663⟩,⟨Z3297,(R (R Z6532 u28 28) u64 64),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3542,(R (R Z6722 u68 68) u70 70),(R u12 Z155 12)⟩,⟨Z1360,Z4552,(R Z7282 u64 64),Z1360⟩,⟨Z2223,Z5438,Z2223,Z2223⟩,⟨(R Z2837 u103 103),(R (R Z5841 u42 42) u106 106),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z3762,(R Z6839 u68 68),(R u12 Z574 12)⟩,⟨(R u93 Z1498 93),Z4706,Z7536,(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z5532,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3004,(R Z6062 u70 70),Z3004,Z3004⟩⟩,⟨⟨Z959,Z4212,(R (R (R Z6984 u28 28) u70 70) u104 104),Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5258,(R (R Z7705 u28 28) u104 104),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z5632 u42 42) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3100,Z6382,Z3100,Z3100⟩⟩,⟨⟨(R Z1170 u24 24),Z4366,(R Z7141 u71 71),(R Z1170 u24 24)⟩,⟨(R u109 Z1917 109),Z5347,(R Z7810 u104 104),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),(R (R Z5733 u42 42) u106 106),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3315,(R Z6568 u64 64),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R Z6612 u104 104),(R u65 Z20 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z4442 u42 42) u106 106),Z7175,(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u39 Z1983 39),Z5377,(R Z7836 u64 64),(R u39 Z1983 39)⟩,⟨Z2757,(R (R Z5754 u42 42) u106 106),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3618,(R (R Z6753 u28 28) u68 68),(R u1 Z408 1)⟩,⟨Z1406,(R (R Z4593 u42 42) u106 106),Z7355,Z1406⟩,⟨(R u12 Z2262 12),(R (R Z5466 u42 42) u106 106),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u88 Z2884 88),Z5864,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z750 u13 13),Z3830,(R (R Z6861 u68 68) u104 104),(R Z750 u13 13)⟩,⟨(R u29 Z1554 29),Z5202,(R Z7579 u28 28),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5558,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3034,(R Z6150 u71 71),Z3034,Z3034⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4247,(R Z7029 u70 70),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1789,Z5282,(R (R Z7732 u28 28) u64 64),Z1789⟩,⟨(R u113 Z2602 113),Z5659,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3199,Z6428,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z6656,(R u1 Z38 1)⟩,⟨Z1307,Z4502,(R Z7216 u28 28),Z1307⟩,⟨(R u39 Z2035 39),(R (R Z5402 u42 42) u106 106),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2782,Z5784,Z2782,Z2782⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3675,(R (R Z6778 u64 64) u68 68),(R (R Z509 u76 76) u106 106)⟩,⟨Z1461,(R (R Z4654 u42 42) u106 106),(R Z7382 u64 64),Z1461⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5493 u42 42) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2947,(R Z5978 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3873,(R (R Z6888 u70 70) u71 71),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5220,(R Z7607 u104 104),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5581,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3054,Z6210,Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1070 93),Z4294,(R (R Z7084 u28 28) u71 71),(R u93 Z1070 93)⟩,⟨Z1825,Z5306,Z7759,Z1825⟩,⟨Z2646,(R (R Z5687 u42 42) u106 106),Z2646,Z2646⟩,⟨Z3246,(R Z6508 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z6696,(R u1 Z92 1)⟩,⟨Z1347,Z4531,Z7252,Z1347⟩,⟨Z2198,Z5422,Z2198,Z2198⟩,⟨(R u39 Z2806 39),Z5808,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z555,Z3719,(R Z6812 u68 68),Z555⟩,⟨(R u93 Z1486 93),Z4674,(R Z7515 u28 28),(R u93 Z1486 93)⟩,⟨Z2329,Z5512,Z2329,Z2329⟩,⟨Z2985,(R Z6014 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z930,(R (R Z3946 u42 42) u106 106),(R Z6949 u70 70),Z930⟩,⟨(R u88 Z1647 88),(R (R Z5240 u42 42) u106 106),(R Z7688 u28 28),(R u88 Z1647 88)⟩,⟨Z2522,(R (R Z5610 u42 42) u106 106),Z2522,Z2522⟩,⟨Z3088,Z6350,Z3088,Z3088⟩⟩,⟨⟨Z1128,Z4336,(R Z7104 u71 71),Z1128⟩,⟨Z1847,Z5329,(R Z7797 u104 104),Z1847⟩,⟨Z2671,Z5712,Z2671,Z2671⟩,⟨Z3301,(R Z6540 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3564,(R (R (R Z6730 u64 64) u68 68) u70 70),(R u1 Z200 1)⟩,⟨(R Z1381 u28 28),(R (R Z4561 u42 42) u106 106),(R Z7291 u64 64),(R Z1381 u28 28)⟩,⟨Z2233,Z5445,Z2233,Z2233⟩,⟨Z2841,(R (R Z5845 u42 42) u106 106),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3767,(R Z6843 u68 68),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),Z4715,(R Z7541 u104 104),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5537,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3011,(R Z6080 u70 70),Z3011,Z3011⟩⟩,⟨⟨Z971,Z4219,(R Z6994 u70 70),Z971⟩,⟨Z1735,Z5264,(R (R Z7709 u28 28) u104 104),Z1735⟩,⟨(R u113 Z2554 113),(R (R Z5637 u42 42) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3104,Z6390,Z3104,Z3104⟩⟩,⟨⟨(R u88 Z1175 88),Z4380,(R (R Z7146 u71 71) u104 104),(R u88 Z1175 88)⟩,⟨Z1936,(R (R Z5356 u42 42) u106 106),Z7818,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z5737 u42 42) u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R Z6624 u104 104),(R u65 Z24 65)⟩,⟨(R u88 Z1249 88),Z4450,(R Z7180 u104 104),(R u88 Z1249 88)⟩,⟨(R u39 Z1987 39),Z5381,(R Z7842 u64 64),(R u39 Z1987 39)⟩,⟨Z2768,(R (R Z5768 u42 42) u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3633,(R Z6759 u68 68),(R u65 Z434 65)⟩,⟨Z1410,Z4599,Z7363,Z1410⟩,⟨Z2285,Z5471,Z2285,Z2285⟩,⟨(R u49 Z2901 49),Z5868,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3847,(R Z6865 u68 68),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1564 29),Z5206,(R Z7583 u28 28),(R u29 Z1564 29)⟩,⟨(R u80 Z2471 80),(R (R Z5569 u42 42) u106 106),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3041,(R Z6164 u71 71),Z3041,Z3041⟩⟩,⟨⟨(R u88 Z1022 88),Z4252,(R Z7039 u71 71),(R u88 Z1022 88)⟩,⟨(R Z1812 u103 103),(R (R Z5293 u42 42) u106 106),(R Z7740 u64 64),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z5665 u42 42) u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3207,Z6436,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z6670 u64 64),(R u1 Z42 1)⟩,⟨(R Z1329 u28 28),Z4511,Z7223,(R Z1329 u28 28)⟩,⟨Z2044,Z5408,Z2044,Z2044⟩,⟨Z2786,Z5788,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z513 12),Z3682,(R Z6797 u68 68),(R u12 Z513 12)⟩,⟨(R Z1465 u76 76),(R (R Z4658 u42 42) u106 106),Z7390,(R Z1465 u76 76)⟩,⟨(R u109 Z2316 109),Z5498,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2959,(R Z5990 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z896,Z3877,(R (R Z6897 u70 70) u71 71),Z896⟩,⟨Z1606,Z5225,Z7612,Z1606⟩,⟨(R u113 Z2509 113),Z5585,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6250 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4304,(R Z7088 u71 71),(R u93 Z1083 93)⟩,⟨Z1829,Z5310,(R Z7770 u104 104),Z1829⟩,⟨Z2650,(R (R Z5691 u42 42) u106 106),Z2650,Z2650⟩,⟨Z3261,(R Z6516 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R Z6708 u64 64),(R u1 Z102 1)⟩,⟨Z1351,Z4538,(R Z7267 u104 104),Z1351⟩,⟨Z2209,Z5427,Z2209,Z2209⟩,⟨Z2818,Z5812,Z2818,Z2818⟩⟩,⟨⟨(R Z559 u76 76),Z3735,(R (R Z6829 u28 28) u68 68),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),Z4682,Z7522,(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5523,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,(R Z6022 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z934,Z4195,(R Z6954 u70 70),Z934⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5245,(R (R Z7696 u28 28) u64 64),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2526 49),Z5616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3092,Z6362,Z3092,Z3092⟩⟩,⟨⟨Z1139,Z4346,(R (R Z7124 u28 28) u71 71),Z1139⟩,⟨(R (R Z1866 u68 68) u104 104),Z5334,(R Z7801 u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2675,(R (R Z5718 u42 42) u106 106),Z2675,Z2675⟩,⟨Z3305,Z6550,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3575,(R (R (R Z6737 u28 28) u68 68) u71 71),(R u14 Z264 14)⟩,⟨(R Z1385 u28 28),Z4565,Z7314,(R Z1385 u28 28)⟩,⟨Z2238,Z5451,Z2238,Z2238⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z5849 u42 42) u106 106),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3793,(R (R Z6848 u68 68) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4724,(R (R Z7545 u64 64) u104 104),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5541,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3017,(R (R Z6100 u64 64) u70 70),Z3017,Z3017⟩⟩,⟨⟨Z983,(R (R Z4227 u42 42) u106 106),(R Z7003 u70 70),Z983⟩,⟨Z1751,Z5268,(R Z7713 u28 28),Z1751⟩,⟨(R u113 Z2558 113),Z5642,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6398 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1183 88),(R (R Z4395 u42 42) u106 106),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u88 Z1183 88)⟩,⟨Z1945,Z5363,Z7823,Z1945⟩,⟨Z2736,Z5741,Z2736,Z2736⟩,⟨Z3325,Z6584,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z6630,(R u65 Z28 65)⟩,⟨(R u29 Z1267 29),Z4472,Z7202,(R u29 Z1267 29)⟩,⟨(R u39 Z1996 39),Z5387,(R Z7848 u64 64),(R u39 Z1996 39)⟩,⟨Z2772,(R (R Z5772 u42 42) u106 106),Z2772,Z2772⟩⟩,⟨⟨Z455,Z3641,(R Z6766 u68 68),Z455⟩,⟨Z1441,Z4614,(R Z7371 u104 104),Z1441⟩,⟨(R Z2293 u76 76),Z5476,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2921 113),(R (R Z5954 u68 68) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z830,Z3855,(R Z6870 u68 68),Z830⟩,⟨(R u29 Z1568 29),Z5211,Z7591,(R u29 Z1568 29)⟩,⟨(R u80 Z2480 80),Z5573,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3045,Z6178,Z3045,Z3045⟩⟩,⟨⟨Z1030,Z4270,(R Z7047 u71 71),Z1030⟩,⟨(R Z1817 u103 103),(R (R Z5297 u42 42) u106 106),(R Z7744 u104 104),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z5670,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3228,(R Z6448 u64 64),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z6680,(R u65 Z69 65)⟩,⟨Z1336,Z4517,(R (R Z7240 u28 28) u104 104),Z1336⟩,⟨(R Z2107 u42 42),Z5412,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u39 Z2793 39),(R (R Z5799 u42 42) u106 106),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u12 Z519 12),Z3691,(R Z6801 u68 68),(R u12 Z519 12)⟩,⟨(R u29 Z1472 29),(R (R Z4663 u42 42) u106 106),Z7492,(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z5502,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2969 u42 42),(R (R Z5998 u68 68) u104 104),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z906,Z3881,(R Z6907 u70 70),Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5230,Z7619,(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z5593,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3080,Z6266,Z3080,Z3080⟩⟩,⟨⟨Z1101,Z4322,(R Z7092 u71 71),Z1101⟩,⟨Z1833,Z5314,Z7776,Z1833⟩,⟨Z2654,Z5695,Z2654,Z2654⟩,⟨Z3293,(R Z6524 u28 28),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R (R Z6714 u68 68) u70 70),(R u65 Z129 65)⟩,⟨Z1356,Z4546,Z7274,Z1356⟩,⟨Z2214,Z5432,Z2214,Z2214⟩,⟨Z2831,Z5816,Z2831,Z2831⟩⟩,⟨⟨(R Z563 u76 76),Z3758,(R (R Z6833 u28 28) u68 68),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z4691,(R Z7531 u104 104),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5528,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z2998 u106 106),(R Z6036 u70 70),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z943,Z4202,(R Z6962 u70 70),Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5251 u42 42) u106 106),(R Z7700 u28 28),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5621,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3096,(R Z6372 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z1161,Z4356,(R Z7133 u71 71),Z1161⟩,⟨(R (R Z1870 u68 68) u104 104),Z5338,(R Z7805 u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2679,Z5722,Z2679,Z2679⟩,⟨Z3311,Z6560,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z314,Z3593,(R (R Z6741 u68 68) u71 71),Z314⟩,⟨Z1391,Z4574,Z7327,Z1391⟩,⟨Z2242,(R (R Z5457 u42 42) u106 106),Z2242,Z2242⟩,⟨Z2867,Z5853,Z2867,Z2867⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3800,(R Z6852 u68 68),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5193,Z7552,(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2412 109),Z5549,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3023,(R (R Z6128 u28 28) u71 71),Z3023,Z3023⟩⟩,⟨⟨Z988,Z4232,(R (R Z7012 u70 70) u104 104),Z988⟩,⟨Z1761,Z5273,(R Z7718 u28 28),Z1761⟩,⟨(R u49 Z2578 49),Z5646,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3158,Z6412,Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4402,(R Z7158 u71 71),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1967,Z5368,Z7827,Z1967⟩,⟨Z2743,Z5745,Z2743,Z2743⟩,⟨Z3331,Z6596,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R Z6604 u104 104),(R u1 Z14 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4418,(R Z7168 u71 71),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z1975 u70 70),Z5373,Z7833,(R Z1975 u70 70)⟩,⟨Z2751,Z5750,Z2751,Z2751⟩⟩,⟨⟨(R u39 Z320 39),Z3615,(R Z6748 u68 68),(R u39 Z320 39)⟩,⟨Z1400,Z4584,(R Z7348 u28 28),Z1400⟩,⟨(R u12 Z2252 12),Z5462,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2877,Z5859,Z2877,Z2877⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3826,(R (R Z6858 u68 68) u104 104),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5198,(R Z7560 u64 64),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),Z5555,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3031,(R (R Z6140 u71 71) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z1005,Z4242,(R (R Z7021 u64 64) u70 70),Z1005⟩,⟨(R u39 Z1782 39),Z5279,(R (R Z7726 u28 28) u64 64),(R u39 Z1782 39)⟩,⟨(R u49 Z2589 49),Z5654,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3195,Z6422,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z6651 u64 64),Z35⟩,⟨(R u93 Z1293 93),Z4492,Z7210,(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),(R (R Z5399 u42 42) u106 106),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2779,Z5780,Z2779,Z2779⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3651,(R Z6773 u68 68),(R (R Z506 u76 76) u78 78)⟩,⟨Z1454,(R (R Z4651 u42 42) u106 106),Z7377,Z1454⟩,⟨(R u45 Z2300 45),(R (R Z5490 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2939 113),(R Z5966 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3864,(R (R Z6877 u64 64) u68 68),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5217,Z7602,(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z5578,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3050,(R Z6202 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4286 u42 42) u106 106),(R Z7064 u71 71),(R u29 Z1051 29)⟩,⟨Z1822,Z5302,Z7750,Z1822⟩,⟨Z2639,Z5676,Z2639,Z2639⟩,⟨Z3237,(R (R Z6502 u28 28) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z6690,(R u1 Z89 1)⟩,⟨Z1344,(R (R Z4527 u42 42) u106 106),(R (R Z7247 u28 28) u64 64),Z1344⟩,⟨Z2189,Z5418,Z2189,Z2189⟩,⟨Z2802,Z5804,Z2802,Z2802⟩⟩,⟨⟨Z550,Z3706,(R Z6809 u68 68),Z550⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4670 u42 42) u106 106),(R Z7500 u64 64),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z5507,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2976,(R Z6008 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z926,Z3886,(R Z6925 u70 70),Z926⟩,⟨(R u88 Z1641 88),Z5236,(R Z7629 u64 64),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),Z5604,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3085,Z6282,Z3085,Z3085⟩⟩,⟨⟨(R Z1119 u24 24),Z4328,(R (R Z7099 u71 71) u104 104),(R Z1119 u24 24)⟩,⟨Z1838,Z5324,(R Z7786 u64 64),Z1838⟩,⟨Z2665,Z5708,Z2665,Z2665⟩,⟨Z3298,Z6534,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3543,(R (R (R Z6723 u68 68) u70 70) u104 104),(R u12 Z161 12)⟩,⟨Z1375,Z4553,Z7283,Z1375⟩,⟨Z2224,Z5439,Z2224,Z2224⟩,⟨(R Z2838 u103 103),(R (R Z5842 u42 42) u106 106),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z580 12),Z3763,(R (R Z6840 u68 68) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z4708,(R Z7538 u64 64),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5533,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3005,(R Z6064 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z960,Z4215,(R (R Z6986 u28 28) u70 70),Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5259,(R (R Z7706 u28 28) u104 104),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z5633 u42 42) u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3101,Z6384,Z3101,Z3101⟩⟩,⟨⟨(R Z1171 u24 24),Z4368,(R Z7143 u71 71),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),Z5351,(R (R Z7811 u64 64) u104 104),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z5734 u42 42) u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3316,(R Z6570 u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R Z6614 u104 104),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4443 u42 42) u106 106),(R Z7177 u28 28),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u39 Z1984 39),Z5378,Z7838,(R u39 Z1984 39)⟩,⟨Z2759,Z5756,Z2759,Z2759⟩⟩,⟨⟨(R u1 Z414 1),Z3619,(R Z6754 u68 68),(R u1 Z414 1)⟩,⟨Z1407,(R (R Z4594 u42 42) u106 106),Z7356,Z1407⟩,⟨Z2273,Z5467,Z2273,Z2273⟩,⟨(R Z2887 u104 104),Z5865,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 Z756 80),Z3842,(R (R (R Z6862 u64 64) u68 68) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),Z5203,(R (R Z7580 u28 28) u104 104),(R u29 Z1555 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5566 u42 42) u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3035,(R Z6154 u71 71),Z3035,Z3035⟩⟩,⟨⟨(R u88 Z1016 88),Z4248,(R (R Z7030 u64 64) u70 70),(R u88 Z1016 88)⟩,⟨Z1799,Z5283,(R Z7733 u104 104),Z1799⟩,⟨(R u113 Z2603 113),Z5660,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3202,Z6430,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z6658,(R u1 Z39 1)⟩,⟨Z1316,Z4506,Z7217,Z1316⟩,⟨(R u39 Z2036 39),Z5404,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2783,Z5785,Z2783,Z2783⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3677,(R Z6793 u68 68),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1462 u76 76),(R (R Z4655 u42 42) u106 106),Z7383,(R Z1462 u76 76)⟩,⟨(R u109 Z2313 109),Z5495,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2950,(R Z5980 u68 68),Z2950,Z2950⟩⟩,⟨⟨Z883,Z3874,(R (R Z6892 u70 70) u71 71),Z883⟩,⟨(R u93 Z1594 93),Z5221,(R Z7608 u104 104),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3055,Z6218,Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1076 93),Z4296,(R Z7085 u71 71),(R u93 Z1076 93)⟩,⟨Z1826,Z5307,Z7761,Z1826⟩,⟨Z2647,(R (R Z5688 u42 42) u106 106),Z2647,Z2647⟩,⟨Z3258,(R Z6510 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R Z6698 u64 64),(R u1 Z99 1)⟩,⟨Z1348,Z4532,Z7260,Z1348⟩,⟨Z2199,(R (R Z5424 u42 42) u106 106),Z2199,Z2199⟩,⟨(R u39 Z2807 39),Z5809,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z556,Z3722,(R Z6813 u68 68),Z556⟩,⟨(R u93 Z1487 93),Z4676,(R Z7516 u28 28),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R Z5514 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2987,(R Z6016 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z931,Z3963,(R Z6950 u70 70),Z931⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5241,(R (R Z7689 u28 28) u104 104),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2523 49),Z5611,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3089,Z6352,Z3089,Z3089⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4342 u42 42) u106 106),(R (R Z7106 u64 64) u71 71),(R u88 Z1132 88)⟩,⟨Z1852,Z5330,(R Z7798 u104 104),Z1852⟩,⟨Z2672,Z5713,Z2672,Z2672⟩,⟨Z3302,Z6542,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3566,(R (R Z6731 u68 68) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1382 u28 28),(R (R Z4562 u42 42) u106 106),Z7307,(R Z1382 u28 28)⟩,⟨Z2235,(R (R Z5447 u42 42) u106 106),Z2235,Z2235⟩,⟨Z2843,(R (R Z5846 u42 42) u106 106),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3771,(R Z6844 u68 68),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4716,(R Z7542 u104 104),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2394 45),Z5538,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3012,(R Z6082 u70 70),Z3012,Z3012⟩⟩,⟨⟨Z979,Z4220,(R Z6995 u70 70),Z979⟩,⟨(R Z1736 u42 42),Z5265,(R (R Z7710 u28 28) u104 104),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),Z5638,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3105,Z6392,Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1178 88),Z4385,(R (R Z7147 u71 71) u104 104),(R u88 Z1178 88)⟩,⟨Z1937,Z5357,Z7819,Z1937⟩,⟨(R u113 Z2720 113),Z5738,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3320,Z6578,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R (R Z6626 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1254,Z4463,Z7182,Z1254⟩,⟨(R u39 Z1990 39),(R (R Z5383 u42 42) u106 106),Z7844,(R u39 Z1990 39)⟩,⟨Z2769,(R (R Z5769 u42 42) u106 106),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z3635,(R Z6760 u68 68),(R u65 Z441 65)⟩,⟨Z1411,Z4602,Z7364,Z1411⟩,⟨(R (R Z2290 u76 76) u106 106),Z5472,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u49 Z2902 49),Z5869,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3848,(R Z6866 u68 68),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1565 29),Z5207,(R Z7586 u28 28),(R u29 Z1565 29)⟩,⟨Z2473,(R (R Z5570 u42 42) u106 106),Z2473,Z2473⟩,⟨Z3042,(R (R Z6166 u64 64) u71 71),Z3042,Z3042⟩⟩,⟨⟨Z1024,Z4256,(R Z7040 u71 71),Z1024⟩,⟨(R Z1813 u103 103),(R (R Z5294 u42 42) u106 106),(R Z7741 u104 104),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z5666,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3208,Z6440,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z6672 u64 64),(R u1 Z43 1)⟩,⟨(R Z1330 u28 28),Z4513,(R Z7226 u64 64),(R Z1330 u28 28)⟩,⟨Z2047,Z5409,Z2047,Z2047⟩,⟨Z2787,(R (R Z5796 u42 42) u106 106),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),Z3684,(R (R Z6798 u68 68) u104 104),(R u12 Z516 12)⟩,⟨(R u29 Z1468 29),(R (R Z4659 u42 42) u106 106),(R Z7391 u64 64),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5499,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2961,(R Z5992 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z897,Z3878,(R (R (R Z6900 u64 64) u70 70) u71 71),Z897⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5226,Z7614,(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2510 113),Z5586,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6252 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4308,(R Z7089 u71 71),(R u93 Z1088 93)⟩,⟨Z1830,Z5311,(R Z7771 u104 104),Z1830⟩,⟨Z2651,(R (R Z5692 u42 42) u106 106),Z2651,Z2651⟩,⟨Z3263,(R Z6518 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z6710 u64 64),(R u1 Z103 1)⟩,⟨Z1353,Z4539,(R Z7268 u104 104),Z1353⟩,⟨Z2210,Z5428,Z2210,Z2210⟩,⟨Z2820,Z5813,Z2820,Z2820⟩⟩,⟨⟨(R Z560 u76 76),Z3739,(R (R Z6830 u28 28) u68 68),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),Z4686,(R Z7523 u104 104),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5525 u42 42) u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z2995 u106 106),(R Z6024 u68 68),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z936,Z4196,(R Z6955 u70 70),Z936⟩,⟨Z1659,Z5246,(R (R Z7697 u28 28) u104 104),Z1659⟩,⟨(R u49 Z2527 49),(R (R Z5618 u42 42) u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3093,Z6366,Z3093,Z3093⟩⟩,⟨⟨(R Z1146 u70 70),Z4349,(R (R (R Z7127 u28 28) u64 64) u71 71),(R Z1146 u70 70)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5335,(R (R Z7802 u64 64) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2676,Z5719,Z2676,Z2676⟩,⟨Z3306,Z6552,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3578,(R (R Z6738 u68 68) u71 71),(R u14 Z265 14)⟩,⟨Z1386,Z4567,Z7315,Z1386⟩,⟨Z2239,Z5452,Z2239,Z2239⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z5850 u42 42) u106 106),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3794,(R Z6849 u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z4726,Z7546,(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R (R Z5544 u42 42) u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3018,(R Z6114 u71 71),Z3018,Z3018⟩⟩,⟨⟨Z984,(R (R Z4228 u42 42) u106 106),(R Z7005 u70 70),Z984⟩,⟨Z1757,(R (R Z5270 u42 42) u106 106),(R Z7714 u28 28),Z1757⟩,⟨Z2575,Z5643,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z4396 u42 42) u106 106),(R Z7152 u71 71),(R Z1200 u71 71)⟩,⟨Z1946,Z5364,Z7824,Z1946⟩,⟨Z2737,Z5742,Z2737,Z2737⟩,⟨Z3326,Z6586,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3384,Z6632,(R u65 Z30 65)⟩,⟨Z1278,Z4478,(R Z7204 u28 28),Z1278⟩,⟨(R u39 Z1997 39),Z5388,(R Z7852 u64 64),(R u39 Z1997 39)⟩,⟨Z2774,(R (R Z5773 u42 42) u106 106),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3642,(R (R Z6768 u28 28) u68 68),Z459⟩,⟨Z1443,Z4616,(R Z7372 u104 104),Z1443⟩,⟨(R (R Z2294 u76 76) u106 106),Z5478,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u113 Z2927 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3856,(R Z6871 u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5212,Z7594,(R u29 Z1569 29)⟩,⟨(R Z2482 u104 104),Z5574,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3046,Z6182,Z3046,Z3046⟩⟩,⟨⟨(R u88 Z1033 88),Z4274,(R Z7054 u71 71),(R u88 Z1033 88)⟩,⟨Z1818,Z5298,(R Z7746 u104 104),Z1818⟩,⟨(R u113 Z2617 113),Z5671,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3232 u64 64),(R Z6494 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z6682,(R u65 Z70 65)⟩,⟨Z1337,Z4518,(R Z7241 u28 28),Z1337⟩,⟨(R u109 Z2121 109),Z5413,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2795 39),(R (R Z5800 u42 42) u106 106),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u12 Z521 12),Z3694,(R Z6802 u68 68),(R u12 Z521 12)⟩,⟨(R u29 Z1473 29),(R (R Z4664 u42 42) u106 106),(R Z7493 u104 104),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z5503,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2970 u42 42),(R (R Z6000 u68 68) u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z907,Z3882,(R (R Z6909 u70 70) u104 104),Z907⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5231,(R Z7622 u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),Z5599,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3081,Z6270,Z3081,Z3081⟩⟩,⟨⟨Z1105,Z4323,(R (R Z7094 u64 64) u71 71),Z1105⟩,⟨Z1834,Z5316,Z7777,Z1834⟩,⟨Z2659,Z5697,Z2659,Z2659⟩,⟨Z3294,(R Z6526 u28 28),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R Z6717 u68 68) u70 70),(R u65 Z130 65)⟩,⟨Z1357,Z4547,(R Z7277 u64 64),Z1357⟩,⟨Z2217,Z5434,Z2217,Z2217⟩,⟨(R Z2834 u103 103),(R (R Z5838 u42 42) u106 106),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z564,Z3759,(R (R Z6834 u28 28) u68 68),Z564⟩,⟨(R u93 Z1495 93),Z4694,Z7532,(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z5529,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2999,(R Z6046 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z953,Z4203,(R Z6965 u70 70),Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R Z7701 u28 28),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5622,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3097,Z6374,Z3097,Z3097⟩⟩,⟨⟨Z1165,Z4360,(R (R Z7137 u71 71) u104 104),Z1165⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5339,(R (R Z7807 u64 64) u104 104),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2680,Z5723,Z2680,Z2680⟩,⟨Z3312,Z6564,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3594,(R (R Z6742 u68 68) u71 71),(R u39 Z315 39)⟩,⟨Z1392,Z4575,(R Z7344 u28 28),Z1392⟩,⟨Z2248,Z5458,Z2248,Z2248⟩,⟨(R u88 Z2870 88),Z5854,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3810,(R Z6853 u68 68),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5194,Z7553,(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z5550,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,(R Z6132 u71 71),Z3026,Z3026⟩⟩,⟨⟨Z989,Z4234,(R (R (R Z7015 u64 64) u70 70) u104 104),Z989⟩,⟨(R Z1762 u106 106),Z5274,(R Z7719 u28 28),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),Z5647,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3180 u64 64),Z6414,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4406,(R Z7159 u71 71),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1971 u104 104),Z5369,Z7828,(R Z1971 u104 104)⟩,⟨Z2747,Z5746,Z2747,Z2747⟩,⟨Z3333,(R Z6598 u64 64),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37699 ok37699)
