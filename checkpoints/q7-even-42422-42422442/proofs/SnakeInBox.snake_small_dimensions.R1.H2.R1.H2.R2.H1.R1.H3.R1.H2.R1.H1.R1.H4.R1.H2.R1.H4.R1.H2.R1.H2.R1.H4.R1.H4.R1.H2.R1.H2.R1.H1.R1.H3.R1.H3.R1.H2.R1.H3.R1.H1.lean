import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 138004682096688) (lf 57349)) (node (lf 1269787) (lf 1008895937332641822) (lf 882786897804951572) (lf 1269787)) (node (lf 12685058221) (lf 112160387203096) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 123158187999296) (lf 1810525) (lf 1810525))) (node (node (lf 40133852209157) (lf 3178809) (lf 130852286480488) (lf 40133852209157)) (node (lf 11208532105) (lf 963870381587324982) (lf 130853024677926) (lf 11208532105)) (node (lf 44535120453701) (lf 774706002158518302) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 9076680864566774104072) (lf 6420178585566483398790)) (node (lf 62125695688721) (lf 1144030862041055299) (lf 1071964470836232240) (lf 62125695688721)) (node (lf 53331750363153) (lf 8264952087519248678956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218401956012) (lf 1071941932995690510) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230220957885309074) (lf 83567716098072) (lf 8707754992490189996044) (lf 7822230220957885309074)) (node (lf 1515577) (lf 8855301925681393827856) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 131953073193006) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 13288128539) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597587) (lf 3375385) (lf 1130538758749208632) (lf 1597587)) (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 90170020102166) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 7526983236581629083676) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1080976068271767624) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3293509) (lf 639585917098639368) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 963875884313002048) (lf 12348883000) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 7084369466302363254814) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1130485979237498892) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 3219847) (lf 1107960283043528712) (lf 44533509398537)) (node (lf 16308920467) (lf 7084234350616960499728) (lf 882806689014251576) (lf 16308920467)) (node (lf 14295916691) (lf 1080958476085690412) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374702) (lf 1130504671472320532) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87421443301511) (lf 734173611149213724) (lf 108861181181966) (lf 87421443301511)) (node (lf 12416639129) (lf 9371900831738748370960) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 7822284277342989189172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 747687708499165220) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1130538759554515012) (lf 13221568645)) (node (lf 1368227) (lf 11678277678) (lf 972859988790083606) (lf 1368227)) (node (lf 12953567420) (lf 7896017197248293535772) (lf 12953567420) (lf 12953567420)) (node (lf 12986944728738600517712) (lf 9371909871923351961676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017453136398098436) (lf 3244369) (lf 675614717875765256) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 116553870278723) (lf 135253218738246) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 10603790366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 972862741059141644) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 783715955024183312) (lf 101164465455116) (lf 1204243)) (node (lf 134702591025317) (lf 6715326490739862650896) (lf 1098986069003403332) (lf 134702591025317)) (node (lf 119311307530437) (lf 8855446056262632734764) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194641) (lf 16845553686) (lf 7584194641) (lf 7584194641))) (node (node (lf 1253401) (lf 13087506460) (lf 9002947934765865107470) (lf 1253401)) (node (lf 417835) (lf 6420241640352802766872) (lf 417835) (lf 417835)) (node (lf 14564384981) (lf 8265105214304626065460) (lf 14564384981) (lf 14564384981)) (node (lf 958573) (lf 1130504672680280102) (lf 958573) (lf 958573)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 114359612014672) (lf 2617434119)) (node (lf 1368103) (lf 918833290969448500) (lf 8707800033984021921814) (lf 1368103)) (node (lf 125908377247941) (lf 112160655638556) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 9371954913417183887446) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3440987) (lf 8707610875103090622472) (lf 7526974222789667537028)) (node (lf 91276186993368266130636814) (lf 14227767363) (lf 135256305746036) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 9371909846634584522782) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 16845488142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 1080971122617221136) (lf 7231871351402665394188) (lf 99516071190675)) (node (lf 65424633159703) (lf 783705504831881232) (lf 1062963868517335120) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7896071250339426730030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 1071941933532561430) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 810734798842003486) (lf 107762072190996) (lf 84122774184073)) (node (lf 2056347) (lf 98966247473176) (lf 2056347) (lf 2056347)) (node (lf 12765570287955020955674) (lf 8265096208204882935862) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 925793) (lf 1107976778201088038) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 138005219033136) (lf 1138821)) (node (lf 1302683) (lf 1144001175226966046) (lf 8707754996888236507156) (lf 1302683)) (node (lf 1564735) (lf 131951596797976) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 8265096213702441074752) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205143286557491204) (lf 3440955) (lf 135250333057128) (lf 9740205143286557491204)) (node (lf 12349391012) (lf 1144014369366499382) (lf 13288128560) (lf 12349391012)) (node (lf 48933703852103) (lf 7895981169550786134046) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 972862740790706184) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 3285391) (lf 8707754990291166740488) (lf 783713206245908614)) (node (lf 62126769446929) (lf 1144031966183538774) (lf 972891874627551280) (lf 62126769446929)) (node (lf 12396716473473078722576) (lf 8264961094718503436332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574767) (lf 1130538755930636302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 918841536568459288) (lf 5534689832924518449166) (lf 1237015)) (node (lf 35737953542169) (lf 954842291477479440) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 9371900848231422787630) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 16846028880) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1130517868833275972) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 954857689941966892) (lf 108861718052886) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 6420241642551826022428) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 16107044936) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3227975) (lf 639585920856735752) (lf 11476787339)) (node (lf 26941055082509) (lf 1008911876090257472) (lf 118760409858116) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 8264961087021922041886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 1130493675819008012) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389090457605750792) (lf 3441021) (lf 7305550241306580729868) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 8855121781696298680336) (lf 891820485338775620) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 8265060173910305767468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 1130512368053829652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 878297595318222876) (lf 130851414065166) (lf 118207768879239)) (node (lf 12416622745) (lf 6420169582758764707864) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 918833285130944564) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896633) (lf 882795697320525860) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 1130522267014070342) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 1008901980485607470) (lf 7674674279463350894614) (lf 10773348927599370608674)) (node (lf 581699) (lf 7896026204447548293148) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 131955623329876) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049483) (lf 3473749) (lf 101164197019656) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 131954482479176) (lf 135253889826896) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 7896125284738862252062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621357445551800420) (lf 1062934733606715404) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161191059) (lf 864770297789153296) (lf 118756651761676) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 86871082516496) (lf 8707800060372300988486) (lf 9002857885867424759972)) (node (lf 121510599237829) (lf 810743595270570030) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584161841) (lf 85222217875478) (lf 7584161841) (lf 7584161841))) (node (node (lf 31337759301641) (lf 963856087936163868) (lf 1062927584633618446) (lf 31337759301641)) (node (lf 1548459) (lf 8264916047727113371672) (lf 1548459) (lf 1548459)) (node (lf 14564384921) (lf 7822284278442500816950) (lf 14564384921) (lf 14564384921)) (node (lf 14093884494345342271550) (lf 1130512369261789222) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 1130534362313244752) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 963869282075697204) (lf 1071939182069088278) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 9371864809538799108124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 698136016694919176) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582788) (lf 3375457) (lf 74773770403848) (lf 7527046286980976582788)) (node (lf 131404458746023) (lf 15033172035) (lf 972868784883105830) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 7084333445201925619756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 85221681004558) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657349) (lf 702645109250031640) (lf 828739301008605196) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 7895990169053459496976) (lf 8781713142954398154832) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 11677532206) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1130538756467507222) (lf 16309182643) (lf 16309182643))) (node (node (lf 119307280507017) (lf 864777994370547742) (lf 9932963860) (lf 119307280507017)) (node (lf 4362575917) (lf 100065759117336) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 9371909859828724056118) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 138001863180336) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 1130512370469748792) (lf 1138823)) (node (lf 10478164998020038606868) (lf 810742501865848876) (lf 8707800032884510294036) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 9371900836136794882072) (lf 8523358271) (lf 8523358271)) (node (lf 761933) (lf 8855401031261475225664) (lf 761933) (lf 761933))) (node (node (lf 9731907719) (lf 3375425) (lf 1130537662727225452) (lf 9731907719)) (node (lf 12349374600) (lf 918841539252813888) (lf 15838576688) (lf 12349374600)) (node (lf 48933166964745) (lf 783713201413275678) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1071941932593037320) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 3277173) (lf 936823496263729160) (lf 26939175854093)) (node (lf 1466419) (lf 1144037463741677664) (lf 118754235842608) (lf 1466419)) (node (lf 132506252353681) (lf 7896071249239915102252) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090799) (lf 16845537300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836387863) (lf 954846689523949592) (lf 6051207674188580175886) (lf 47830836387863)) (node (lf 12416639157) (lf 112159850332176) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 8855446057362144362542) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 2056296) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 138001863475268) (lf 2483134469)) (node (lf 855771350710796430) (lf 1080958479508570156) (lf 129752439291926) (lf 855771350710796430)) (node (lf 17114325151) (lf 8855211860285916020764) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 1144031961552699464) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3408201) (lf 7674512142180183867400) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1144019866924638272) (lf 134153572876356) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 7527136360068471586846) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 828747552983023628) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 3383707) (lf 7305577262904345001996) (lf 114908697059465)) (node (lf 64324987297813) (lf 6420169578360718196752) (lf 7969930296323065118788) (lf 64324987297813)) (node (lf 64327672045637) (lf 131952938975276) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211049) (lf 85222084116500) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 864780749122306076) (lf 891790796242944014) (lf 118208171532423)) (node (lf 1581241) (lf 8264843990133075312664) (lf 1581241) (lf 1581241)) (node (lf 53332287332425) (lf 7896125296833490157620) (lf 53332287332425) (lf 53332287332425)) (node (lf 16510779576) (lf 90170356203556) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1071965573368102982) (lf 1105927)) (node (lf 11611185285) (lf 1144009973803499566) (lf 7674728322658879438870) (lf 11611185285)) (node (lf 1630403) (lf 105563585773596) (lf 1630403) (lf 1630403)) (node (lf 123709823844560) (lf 131956428636256) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112709673787525) (lf 3408215) (lf 118756383326216) (lf 112709673787525)) (node (lf 26941189349415) (lf 13691805772) (lf 135254426697816) (lf 26941189349415)) (node (lf 130305886871749) (lf 117658348077086) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551784008) (lf 1098963530625744908) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 135249326424076) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 7084324422609508073488) (lf 972886378143219782) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 819750794525327406) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990160) (lf 1130511268676403222) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48929945329673) (lf 1144003926019784732) (lf 7305586274501646270484) (lf 48929945329673)) (node (lf 1564843) (lf 783709902878392344) (lf 1564843) (lf 1564843)) (node (lf 15101272217) (lf 12214403126) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678910) (lf 1130522264866586662) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 118757658525784) (lf 11208351879)) (node (lf 15503581351) (lf 1080962877555081268) (lf 108862657576996) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 7896161312436369653788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 698140414741495816) (lf 1892547) (lf 1892547))) (node (node (lf 9961448974183116652550) (lf 3342691) (lf 7674674271766769500168) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 16107724912) (lf 8781623047872106397734) (lf 1071952929991475342)) (node (lf 1712209) (lf 7895990184446622285868) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 891797947900542990) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235077) (lf 810737553325326360) (lf 76972793659404) (lf 117108257235077)) (node (lf 135801968418967) (lf 98965710602256) (lf 1071986461069115496) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 1080959575597318190) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 393243) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 918823944785068062) (lf 7305658332095684329492) (lf 119309428007061)) (node (lf 4094074909) (lf 7822284261949826400280) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 12885491776) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 138002668585008) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 138001058168888) (lf 1204363)) (node (lf 846763051944411276) (lf 94568939323436) (lf 1062930883168501780) (lf 846763051944411276)) (node (lf 4228243487) (lf 9371954879332323426328) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 9372026958916594040896) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3522881) (lf 1130538762775740532) (lf 10268778629)) (node (lf 11611234443) (lf 954868679756480547) (lf 107764488110136) (lf 11611234443)) (node (lf 44535120437257) (lf 8855220868584682405918) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1130481581190922252) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398543) (lf 3277175) (lf 972852293282758664) (lf 44533509398543)) (node (lf 12148170899) (lf 5829855753602429288464) (lf 129749620686896) (lf 12148170899)) (node (lf 131956429430928) (lf 11543314476) (lf 131956429430928) (lf 131956429430928)) (node (lf 140203773485231) (lf 1130494775867523092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517546404981246148614) (lf 1080971123154092056) (lf 91268994875406) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 123154966773776) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 7896026217641687826484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 16375513115) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 1130534361507938372) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 95668450951214) (lf 738672805482364950) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 8264925057125391384604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 131955086458956) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3440973) (lf 7231799291609604079624) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 1335368) (lf 13288407110) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 8265006123018195828766) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 891797947766325260) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 734173610343907344) (lf 7969669056758351577100) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 7822122127965194256400) (lf 9076734940747651481668) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 9371900847131911159852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 1130534358286712852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900690) (lf 107212853280796) (lf 7969885230639977381902) (lf 7896026205551489900690)) (node (lf 499755) (lf 7084261376612771282968) (lf 499755) (lf 499755)) (node (lf 12691760790363645214744) (lf 131953475846196) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16376332472) (lf 1098968479434702884) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 1107994370387132486) (lf 4764803079)) (node (lf 99517413499013) (lf 864790088998453300) (lf 7674737329858134196246) (lf 99517413499013)) (node (lf 46734412161093) (lf 8855301932278463594524) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 9371909876321398472788) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3178841) (lf 134149546344456) (lf 95118293049477)) (node (lf 61026184060943) (lf 1008918473160097859) (lf 16509747304) (lf 61026184060943)) (node (lf 130306155323589) (lf 8265096195010743402526) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 698139315632504846) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 963849490866397200) (lf 7674584201973245181964) (lf 46731190542357)) (node (lf 31339772698647) (lf 7822194185559232315408) (lf 1098987168515031110) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 8855256906177794457646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175186128) (lf 972862741730230294) (lf 16175186128) (lf 16175186128))) (node (node (lf 10330573011789929414664) (lf 774706001822973982) (lf 90169885884436) (lf 10330573011789929414664)) (node (lf 1466523) (lf 8855220865286147522584) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 117659958689846) (lf 761931) (lf 761931)) (node (lf 1040497) (lf 1071947981182058534) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1130534362850115672) (lf 13356032135)) (node (lf 100617059360903) (lf 100060390514742) (lf 135250937036836) (lf 100617059360903)) (node (lf 117661100425350) (lf 9371954881531346681884) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925283) (lf 738675560167014408) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387271) (lf 3260777) (lf 7969876220142187741192) (lf 96216999387271)) (node (lf 26941189365777) (lf 1008922871206674499) (lf 936849882931986480) (lf 26941189365777)) (node (lf 62128917192781) (lf 810742495758942252) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 972862741193359374) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 864780748853870616) (lf 7969876222341210996748) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 864770298124697616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 8265060175009817395246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 16845832248) (lf 16443662517) (lf 16443662517))) (node (node (lf 972878684850667668) (lf 954852741804097566) (lf 9002839851673342902292) (lf 972878684850667668)) (node (lf 499741) (lf 9371810764144247308312) (lf 499741) (lf 499741)) (node (lf 1728667) (lf 112163071557696) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 16845176880) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 134150821412912) (lf 90117)) (node (lf 237595) (lf 1008893184392585246) (lf 7674737328758622568468) (lf 237595)) (node (lf 12685058205) (lf 116558433779736) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 131954281152576) (lf 6510321749) (lf 6510321749))) (node (node (lf 40133852274697) (lf 3277113) (lf 138004682096744) (lf 40133852274697)) (node (lf 12416508041) (lf 1008906378532118582) (lf 135251071254566) (lf 12416508041)) (node (lf 48933166964805) (lf 7527046288075924013086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 891797947497889800) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 3244397) (lf 7674737322161552801800) (lf 711647915559436422)) (node (lf 35737416605713) (lf 1080981569252753494) (lf 972886377069330480) (lf 35737416605713)) (node (lf 62127843385361) (lf 8855247897879028072492) (lf 62127843385361) (lf 62127843385361)) (node (lf 1067481769849749676) (lf 1130534357884059662) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 107212584845336) (lf 972854492306014220) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 9371810759746200797200) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 139649654702126) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 13288824902) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 891820488761327684) (lf 7158066364012550996100)) (node (lf 1302559) (lf 11544059948) (lf 10066722838) (lf 1302559)) (node (lf 12953575583) (lf 86871887822876) (lf 12953575583) (lf 12953575583)) (node (lf 1008927826794610844) (lf 1144026463994478664) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9597722763) (lf 3342661) (lf 7231763262812585050120) (lf 9597722763)) (node (lf 1417261) (lf 963875879145463872) (lf 135252279214136) (lf 1417261)) (node (lf 48933703852041) (lf 819741998432305182) (lf 48933703852041) (lf 48933703852041)) (node (lf 1099008066820014244) (lf 10403020812) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10035244958226898321416) (lf 3375485) (lf 9003074032256896827400) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 684626313029550096) (lf 891813888269008952) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1144008871808401452) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788341934) (lf 882790749048438804) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 114358739402766) (lf 100615985504407)) (node (lf 12953526453) (lf 8855446040869469945872) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 7896071253637961613364) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 90170355744804) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 936857584546742342) (lf 10000375941)) (node (lf 1400995) (lf 13087653934) (lf 82470351798294) (lf 1400995)) (node (lf 12953567416) (lf 8264952078723155656732) (lf 12953567416) (lf 12953567416)) (node (lf 123710025179345) (lf 8855446073854818779212) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 86321394720907) (lf 3375445) (lf 8707538817509052563464) (lf 86321394720907)) (node (lf 846771849111306380) (lf 116561319460936) (lf 118761215164496) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 954849988058873886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 1130522263121756172) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 107761535320076) (lf 1543675923)) (node (lf 134702591025301) (lf 7084261372214724771856) (lf 1107993268392362052) (lf 134702591025301)) (node (lf 119311307530389) (lf 9371954890327439704108) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194609) (lf 738675561106538518) (lf 7584194609) (lf 7584194609))) (node (node (lf 13745439023113) (lf 954852741669879836) (lf 972855591817641998) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 7084324427007554584600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441764505) (lf 8855446060660679245876) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711431637323710524) (lf 882796796832153638) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 1062963871671484496) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 12080930868) (lf 972859989864153110) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 7822338307344378200092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 9372026971011221946454) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 882780298319101960) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 14228676692) (lf 972867685371478052) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8855446048566051340318) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 738675560569667598) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 1144003925214478352) (lf 7305658327697637818380) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 7527055287578597376016) (lf 1071971067906293840) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 8265006131814288850990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 1130534358420930582) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 819744752982736926) (lf 108861583835156) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 7896017195049270280216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 8855392018564662329398) (lf 1827037) (lf 1827037)) (node (lf 925761) (lf 1130538757541249062) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 882806692436803640) (lf 1204357)) (node (lf 1269907) (lf 1144021518340046878) (lf 8781541973183208931348) (lf 1269907)) (node (lf 4362592311) (lf 139648178307096) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8855392024062220468288) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205143287027277830) (lf 3473723) (lf 138005219033192) (lf 9740205143287027277830)) (node (lf 11141415048) (lf 105557948653632) (lf 13959299120) (lf 11141415048)) (node (lf 57729796874311) (lf 8264916051025648255006) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 137997836943368) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3342703) (lf 8781541966586139164680) (lf 783713206178758790)) (node (lf 11216124826914795126800) (lf 1080987066810892384) (lf 114356189265968) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 864785691287486508) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 698140415546802196) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 17044108140563) (lf 10201096216) (lf 81373390077966) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 963849490866438160) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116164807) (lf 8265105211006091182126) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783987) (lf 14496784472) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 972885282054144068) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 1008900885470511148) (lf 114359276273686) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 6641602571436743295004) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 17046683720) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3293511) (lf 81372987424776) (lf 13624270987)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 13154189380) (lf 59926672416805)) (node (lf 7181279307) (lf 8855256897381701435422) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 747682759690207244) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605734408) (lf 3473789) (lf 7969633027961332547596) (lf 10035389090457605734408)) (node (lf 31339638464533) (lf 9371630615761105649680) (lf 8707755023276515573828) (lf 31339638464533)) (node (lf 1744981) (lf 116559775957036) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 936833944576983060) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615985488019) (lf 810737553593761820) (lf 135249460641806) (lf 100615985488019)) (node (lf 1515701) (lf 7084252369413516525592) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 12080185396) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577667257) (lf 891802896575283236) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 108862053875782) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 1008913530592428078) (lf 7969822184643240591382) (lf 10773348923200854310916)) (node (lf 614467) (lf 8264961085922410414108) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 123159664394326) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093899) (lf 3490133) (lf 107761266884616) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 139646433034307) (lf 14496366680) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 8265060166213724373022) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 1130533258238197772) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 89619861930000) (lf 9396092940) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8264852992934283558928) (lf 8781587036667273412678) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 98967723868206) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 137998776008726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945346057) (lf 1008895937198424092) (lf 82473304375316) (lf 48929945346057)) (node (lf 1548443) (lf 8855211858086892765208) (lf 1548443) (lf 1548443)) (node (lf 15101272277) (lf 7896071254737473241142) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388959) (lf 936839992360697894) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 1130537660848177232) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 91270471270436) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 117658213859356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3408225) (lf 1071931485487235080) (lf 1171471)) (node (lf 131403384938639) (lf 15033983072) (lf 7969876236634862157862) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 783720897994670124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 1130504671069667342) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339658901) (lf 711652308504789016) (lf 882782497342357516) (lf 99516339658901)) (node (lf 101717107859607) (lf 8264925050528321617936) (lf 1062968266563846232) (lf 101717107859607)) (node (lf 65426915254295) (lf 954858784151896110) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 11007123492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007063) (lf 878307491057238046) (lf 129752305074196) (lf 119309428007063)) (node (lf 4362575901) (lf 8264961083723387158552) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 8855446061760190873654) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 108862053597232) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 936849887965347896) (lf 1204359)) (node (lf 10478164998020038606860) (lf 864785697394393132) (lf 9002947938064399990804) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 8855401009271242670104) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 9371909865326282195008) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778631) (lf 3408193) (lf 1130537662861443182) (lf 10268778631)) (node (lf 1400875) (lf 12886237248) (lf 15972810800) (lf 1400875)) (node (lf 57729259986953) (lf 95668115193886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1098963530357309448) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898509) (lf 3342709) (lf 8707800026287440527368) (lf 44531361898509)) (node (lf 3691421747) (lf 1144046257687216240) (lf 1062968266563715120) (lf 3691421747)) (node (lf 131956429430988) (lf 8265006130714777223212) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735783) (lf 738675560972320788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447000599) (lf 963853888912908312) (lf 6789077437138304417806) (lf 47832447000599)) (node (lf 101717107974297) (lf 9371864802941729341456) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 9371954891426951331886) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 15838961772) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 1062957274601717828) (lf 4630618117)) (node (lf 999886538786652302) (lf 1080971124496269356) (lf 130851950936086) (lf 999886538786652302)) (node (lf 9371810785588483047582) (lf 7084333436405832597532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 1144037459110920264) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740152582155) (lf 3457353) (lf 666607518621007880) (lf 24740152582155)) (node (lf 90673421184014633310388236) (lf 1144021520621748288) (lf 135253084520516) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 105563719991326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 1130504670935449612) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697043081) (lf 3506559) (lf 82472767504396) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 6641530507245635469328) (lf 936856481612562500) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 7896161321232462676012) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 137998642249748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 864776894858919964) (lf 972855590743572494) (lf 118209782210711)) (node (lf 12953526425) (lf 8855139800492854706200) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 8265060178308352278580) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306548920) (lf 1062939682415673380) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 1130534361642156102) (lf 1006706695)) (node (lf 15369347237) (lf 1144009971319988270) (lf 7969876227838769135638) (lf 15369347237)) (node (lf 1663171) (lf 7822284264148849655836) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 139653010145376) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 3424599) (lf 9127657480) (lf 95118293082253)) (node (lf 26941189349391) (lf 954875282128011340) (lf 15838576744) (lf 26941189349391)) (node (lf 112713566560397) (lf 123155906297886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1130537656284774412) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 13087408144) (lf 6125057699778824273932) (lf 1220629)) (node (lf 1499191) (lf 774698305577123856) (lf 8707836089169320017990) (lf 1499191)) (node (lf 134705007206597) (lf 100067235512366) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175186156) (lf 891797948437413910) (lf 16175186156) (lf 16175186156))) (node (node (lf 48932092846101) (lf 1144000075715338268) (lf 7674521155976508391444) (lf 48932092846101)) (node (lf 1564827) (lf 95667712540696) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 963870381587365942) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1148555360443547838) (lf 91269867831334) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 138003205652568) (lf 13355835527)) (node (lf 12282290311) (lf 1144013272338382900) (lf 114360215797796) (lf 12282290311)) (node (lf 98531217821732469624815622) (lf 8265096193911231774748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3178857) (lf 828737105206640648) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 17046683715) (lf 1062940778773151782) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 8264925065921484406828) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1130512367651176462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136316053) (lf 810731500307120152) (lf 1062926485121531916) (lf 117110136316053)) (node (lf 135801968320663) (lf 7822230214356251344912) (lf 1099008059235991656) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1144009971320029230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1269808) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 918821190502998046) (lf 9002758786880050085908) (lf 119309428007049)) (node (lf 499765) (lf 7896071238244798824472) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 954868679756546112) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 118757658394672) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 1130533261190987832) (lf 1335435)) (node (lf 990878240020267148) (lf 94562832375852) (lf 1098959680724336660) (lf 990878240020267148)) (node (lf 8523341871) (lf 9372026936926361485336) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 13690830920) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268844169) (lf 3547567) (lf 76974940848136) (lf 10268844169)) (node (lf 15772000427) (lf 954868685058244672) (lf 108863999754296) (lf 15772000427)) (node (lf 57730333745221) (lf 810734799177547806) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 698139315498287116) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 3342711) (lf 8707836055084459556872) (lf 26939175837705)) (node (lf 16308936883) (lf 6346364587667236257808) (lf 130849266532400) (lf 16308936883)) (node (lf 5839167571) (lf 954857684640268332) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 85222083657748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 1144003925751349272) (lf 9529851918) (lf 87421443301523)) (node (lf 12953526455) (lf 131951059927056) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 8264961099116549947444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 16846323828) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 1098986071620747332) (lf 9463472261)) (node (lf 303139) (lf 107214061240366) (lf 7305649325995941199894) (lf 303139)) (node (lf 106115624304824) (lf 8855220867485170778140) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587295) (lf 139651667968076) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217805837) (lf 3457357) (lf 7305586267904576503816) (lf 42334217805837)) (node (lf 130303739125925) (lf 589891) (lf 129755660517446) (lf 130303739125925)) (node (lf 44535388872717) (lf 8855301933377975222302) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1130512367516958732) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941237388) (lf 711647910458277904) (lf 90169349013516) (lf 114358941237388)) (node (lf 101716973740181) (lf 8855139796094808195088) (lf 972885278631592004) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 8265105209906579554348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 1130537656821645332) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026202252887867526) (lf 918820090991370268) (lf 891790798524825614) (lf 7896026202252887867526)) (node (lf 516147) (lf 86871619387416) (lf 516147) (lf 516147)) (node (lf 12691792317210438467608) (lf 139650057355316) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 1107975678689460260) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 1130538759688732742) (lf 1543626759)) (node (lf 125906229502117) (lf 98966985834548) (lf 7969885235038023893014) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 918820090991411228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 8855446078252865290324) (lf 843843) (lf 843843))) (node (node (lf 112710479093893) (lf 3277145) (lf 135249057988616) (lf 112710479093893)) (node (lf 25841409253391) (lf 1080976071694614604) (lf 134156257230956) (lf 25841409253391)) (node (lf 114912724033677) (lf 9371900839435329765406) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 698140415144149006) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 1008895936393117712) (lf 7969732107153134878732) (lf 46732801155093)) (node (lf 65424767508519) (lf 8264916043329066860560) (lf 1107994367903989830) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 864786790799114286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175169744) (lf 1130522263792844822) (lf 16175169744) (lf 16175169744))) (node (node (lf 10330573028832560988180) (lf 783715955963707422) (lf 91269397528596) (lf 10330573028832560988180)) (node (lf 2056371) (lf 9371729699350954491928) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 123157516910646) (lf 761883) (lf 761883)) (node (lf 1040481) (lf 1130534359494672422) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 1130538760896692312) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 12214362166) (lf 11140464678) (lf 127005875364007)) (node (lf 126457193447558) (lf 6420241643651337650206) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990851) (lf 747682759421771784) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 3309929) (lf 882780300735184904) (lf 96217938927759)) (node (lf 62125695688749) (lf 1080980469741125716) (lf 891820483057057840) (lf 62125695688749)) (node (lf 53331750395921) (lf 7527082324569524437036) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152652) (lf 85221681463310) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283269) (lf 864774695835664408) (lf 882782499758440460) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 105562780467216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 116559910174766) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547861) (lf 13153894427) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 954849988058832926) (lf 7305793440084505690132) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 10201137176) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 8265060184905422045248) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 129752774836272) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 138005084799024) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1080950779504255006) (lf 7969885233938512265236) (lf 253979)) (node (lf 12684992669) (lf 117657945423896) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 139650862661696) (lf 6510321741) (lf 6510321741))) (node (node (lf 9739988966106397196292) (lf 3359035) (lf 134150821412968) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 1080963977066709046) (lf 12348489776) (lf 12416491657)) (node (lf 57729259987013) (lf 94568603549726) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130512367248523272) (lf 7315726437) (lf 7315726437))) (node (node (lf 783705509597364358) (lf 3309933) (lf 7969885227341442498568) (lf 783705509597364358)) (node (lf 62126769446957) (lf 1080981565829988419) (lf 108858631045168) (lf 62126769446957)) (node (lf 62128917192721) (lf 819749695013699628) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994217999302828) (lf 1098963530759962638) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822230220957683957892) (lf 918823944382414872) (lf 8707836057283482812428) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 918813493921644560) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 8265096203806836424750) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 16845946950) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1130512371275055172) (lf 1089541)) (node (lf 10551816850382935736334) (lf 11543273516) (lf 101165136543766) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 8264852999531353325596) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 14362001480) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3162439) (lf 7305550239107557474312) (lf 11476770955)) (node (lf 26941055131685) (lf 963877535526600768) (lf 108864805060676) (lf 26941055131685)) (node (lf 57729796874249) (lf 7527091324072197799966) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 78074720927756) (lf 10035389073414974177288)) (node (lf 1482805) (lf 83572547584016) (lf 7674737355146901635140) (lf 1482805)) (node (lf 14430134419) (lf 112161729380396) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1130511268542185492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171548823) (lf 774704902311346204) (lf 118756785979406) (lf 118208171548823)) (node (lf 106115288703129) (lf 9371954874934276915216) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 8265006135112823734324) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 137999715532836) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 1130517868967493702) (lf 11074117765)) (node (lf 1466531) (lf 963865983540813870) (lf 1071939182068629526) (lf 1466531)) (node (lf 12953551032) (lf 7084369465202851627036) (lf 12953551032) (lf 12953551032)) (node (lf 123709890961617) (lf 9371954907919625748556) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743115) (lf 3391829) (lf 90169080578056) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 117653516124227) (lf 13959495760) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 963857187447832606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1108016365720617126) (lf 85221547245580) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 108861046964236) (lf 10134659219)) (node (lf 134702322458773) (lf 711647910793822224) (lf 7969930297422576746566) (lf 134702322458773)) (node (lf 134704470319301) (lf 9372026947921477763116) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722499121) (lf 747682760361295894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759301653) (lf 954848888547205148) (lf 8707836058382994440206) (lf 31337759301653)) (node (lf 1564861) (lf 774702703623634968) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 9371954894725486215220) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 1130511269750145062) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 1130533262801600592) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 12080144436) (lf 8707836062781040951318) (lf 10847144912193109418018)) (node (lf 1026937276964839618) (lf 8265060165114212745244) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925349) (lf 9372026976508780085344) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3539291) (lf 891787497708060680) (lf 7527046286980976582794)) (node (lf 91277957943850287122169870) (lf 14362001475) (lf 8707836070477622345764) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 9371954882630858309662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 747682759824424974) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626131) (lf 1143993478645571600) (lf 7969741114352389636108) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 95667175669776) (lf 1098992666073170000) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 8855301942174068244526) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1098963531296833558) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507029) (lf 819741998096760862) (lf 114359142055956) (lf 119307280507029)) (node (lf 1548349) (lf 8264952076524132401176) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 8265105215404137693238) (lf 1810643) (lf 1810643)) (node (lf 794689) (lf 138001057775664) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1130511270958104632) (lf 1335429)) (node (lf 1269899) (lf 783720904101576748) (lf 9002902902068126203924) (lf 1269899)) (node (lf 4362592303) (lf 8265096191712208519192) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 9371900858127027437632) (lf 761941) (lf 761941))) (node (node (lf 9740205143287027277828) (lf 3506491) (lf 1130534364192292972) (lf 9740205143287027277828)) (node (lf 101166211170440) (lf 107215269199936) (lf 14496235568) (lf 101166211170440)) (node (lf 44535120453641) (lf 8855211861385427648542) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 1062934733338279944) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3482023) (lf 9076689871766028861448) (lf 1187857)) (node (lf 11216124835161333678096) (lf 1080987068958376032) (lf 1062963868517138480) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 105564659515436) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143666995246) (lf 1130485979774369812) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238247673875) (lf 13087473688) (lf 9002677718788222386190) (lf 30238247673875)) (node (lf 1405158271937314840) (lf 1080943082922901520) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 118211661586583) (lf 8855401021365870575662) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 16846094424) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 1130522266879852612) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 1008900880973979692) (lf 118757322850326) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 7527046286976412385308) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 963886874261880904) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624500363) (lf 3342663) (lf 7231790284410349322248) (lf 13624500363)) (node (lf 59926672416781) (lf 1080969474624847936) (lf 129755526299716) (lf 59926672416781)) (node (lf 15772262603) (lf 9371765731446508404766) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 85221546786828) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 3506557) (lf 8707502790911056789516) (lf 79724190736521)) (node (lf 64325255864357) (lf 5829873768000938803216) (lf 8781541999571487998020) (lf 64325255864357)) (node (lf 64327403610181) (lf 117659287601196) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 1130517865612050452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 810733699330375708) (lf 7969741115451901263886) (lf 118208171532435)) (node (lf 12416622745) (lf 702645109585575960) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 954862082686779444) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443449529) (lf 1130512369127571492) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 138001997692998) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 1080959579020197934) (lf 828744801788035094) (lf 10773348927598900822020)) (node (lf 680003) (lf 864776895194464284) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 131955757547606) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321394720901) (lf 3539285) (lf 108860778528776) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 139651063988296) (lf 129756868477016) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 9371864810638310735902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 1071941932861472780) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 107212047974416) (lf 129751768203276) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 6420241635954756255760) (lf 9002947965552190685254) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 8264952088618760306734) (lf 134704738771141) (lf 134704738771141)) (node (lf 7583965233) (lf 1130504671606538262) (lf 7583965233) (lf 7583965233))) (node (node (lf 48932092846103) (lf 1008913529384468508) (lf 675621311187435540) (lf 48932092846103)) (node (lf 2056381) (lf 6715398552731947221016) (lf 2056381) (lf 2056381)) (node (lf 123709622493337) (lf 8265006136212335362102) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388927) (lf 1130517866820010022) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 1107999867945271376) (lf 13355786375)) (node (lf 12282355879) (lf 1008905279020490804) (lf 11006246948) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 123155772080156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 698139315229851656) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3514795) (lf 7231952413996934955016) (lf 25840603766799)) (node (lf 855780147877691534) (lf 16107462768) (lf 8707800042780114944038) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 7527055302971760164908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 882790748645785614) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525703317) (lf 774708756306296856) (lf 891789696731316236) (lf 117108525703317)) (node (lf 135802102669479) (lf 8855220860888101011472) (lf 8781713147352444665944) (lf 135802102669479)) (node (lf 65426780905495) (lf 963865983540854830) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 11141341222) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 86866250981406) (lf 134150351650836) (lf 101715094446217)) (node (lf 532541) (lf 8855256894083166552088) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 9371954895824997842998) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 138001997414448) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1130517868027969592) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 864785690951942188) (lf 972858890352525332) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 9371909843336049639448) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 8855446067257749012544) (lf 761885) (lf 761885))) (node (node (lf 84122371432581) (lf 3440961) (lf 1108016360619688046) (lf 84122371432581)) (node (lf 3154485291) (lf 12885450816) (lf 16375513136) (lf 3154485291)) (node (lf 48933703852101) (lf 7895990176750040891422) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 1107970729612066824) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 3162487) (lf 8781587002582412951560) (lf 26939175854089)) (node (lf 3691405331) (lf 1144046255204073539) (lf 1071975465952673840) (lf 3691405331)) (node (lf 123159329734800) (lf 8855301941074556616748) (lf 123159329734800) (lf 123159329734800)) (node (lf 132507192058031) (lf 1130493676355878932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 1008895936929988632) (lf 7969669057857863204878) (lf 30238650327059)) (node (lf 12416639157) (lf 116557896908816) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9372026949020989390894) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 15973179502) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 1130533261996294212) (lf 2483200005)) (node (lf 999903581552459926) (lf 819750800632234030) (lf 134150485868566) (lf 999903581552459926)) (node (lf 1581121) (lf 95667980976156) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 117661435084876) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740957921293) (lf 3375437) (lf 8707529810309797806088) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 112155286896707) (lf 114362497499206) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7822284265248361283614) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 882790748511567884) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724123619464) (lf 734170311808974864) (lf 675616913140924428) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 702640711539064848) (lf 8707800059272789360708) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 8265096202707324796972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 1062934734143586324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 878307490923020316) (lf 7969876223440722624526) (lf 6715326495144419672198)) (node (lf 1515673) (lf 6420178589958019465240) (lf 1515673) (lf 1515673)) (node (lf 48933972287513) (lf 8855355988668131672116) (lf 48933972287513) (lf 48933972287513)) (node (lf 135256306548920) (lf 1130533259848810532) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 1098987171132375110) (lf 1543577607)) (node (lf 12148056197) (lf 819754092724666420) (lf 882787997316579350) (lf 12148056197)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 139654083887216) (lf 876645) (lf 876645))) (node (node (lf 112710479126669) (lf 3490135) (lf 129751499767816) (lf 112710479126669)) (node (lf 26941189316623) (lf 954875276826345539) (lf 15972810856) (lf 26941189316623)) (node (lf 130305886871693) (lf 131951999451166) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535279146) (lf 1107970729880502284) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 15944596496403) (lf 954852740864573456) (lf 738667307924226060) (lf 15944596496403)) (node (lf 31339772796967) (lf 7527046280379342618640) (lf 8781623065464292442182) (lf 31339772796967)) (node (lf 121510330671253) (lf 7896026214343152943150) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990160) (lf 1130512368188047382) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48932092846089) (lf 1144021518205829148) (lf 675621314945531924) (lf 48932092846089)) (node (lf 2056383) (lf 7895990173451506008088) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 7896125297933001785398) (lf 778333) (lf 778333)) (node (lf 1148555359906676926) (lf 137999850209318) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 1130533263338471512) (lf 11208417415)) (node (lf 15503646887) (lf 1144013269854871604) (lf 11006705700) (lf 15503646887)) (node (lf 127008023044231) (lf 8855392004271011168284) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 10402988040) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3211625) (lf 7305793433487435923464) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 17047249022) (lf 882806686598234160) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 8855220876281263800364) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 936833944174329870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 7231952416195958210572) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 100065222246416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 112161863598126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724904574675183108148) (lf 2056240) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 10940039198) (lf 891794094777827348) (lf 828746454143238280)) (node (lf 4094009373) (lf 8265006119719660945432) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 1008911876090298432) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 138003205521456) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3277079) (lf 1130534360702631992) (lf 1597579)) (node (lf 990895282651873428) (lf 107213927022636) (lf 9003083046053221351444) (lf 990895282651873428)) (node (lf 8523341855) (lf 6346391615862070296604) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 954875276826345544) (lf 14832804045) (lf 14832804045))) (node (node (lf 684626317392527492) (lf 3195205) (lf 7969624018563054534664) (lf 684626317392527492)) (node (lf 11745452171) (lf 954868679756505152) (lf 114361557975096) (lf 11745452171)) (node (lf 48933166948361) (lf 8264952079822667284510) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1130484879725854732) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 3449251) (lf 8781623031379431981064) (lf 44531361882121)) (node (lf 12282388627) (lf 6420151563962208682000) (lf 1071986461069115440) (lf 12282388627)) (node (lf 14430150867) (lf 963864884029227052) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 137998641790996) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100615582834835) (lf 1143997876692082712) (lf 101164599672846) (lf 100615582834835)) (node (lf 12416639129) (lf 139647641436176) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 8855256909476329340980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 16510050422) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 1130537660042870852) (lf 10000343173)) (node (lf 319523) (lf 918829992434565166) (lf 7969732112650693017622) (lf 319523)) (node (lf 106115624304824) (lf 7084360458003596869660) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 8265105227498765598796) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 7674521149379438624776) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1597512) (lf 130855172161606) (lf 103915460010125)) (node (lf 59928820162573) (lf 9371810767442782191646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 936833944040112140) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941237384) (lf 774708755769425936) (lf 91268860657676) (lf 114358941237384)) (node (lf 134702322573477) (lf 6346391609265000529936) (lf 8781623064364780814404) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 8855401020266358947884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 1130538756333289492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 10940022812) (lf 7969930266636251168782) (lf 7896026205551489900678)) (node (lf 516139) (lf 8264852997332330070040) (lf 516139) (lf 516139)) (node (lf 12691792317210304249880) (lf 7896161325630509187124) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056435) (lf 91269867372582) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 972891879123910736) (lf 2617368583)) (node (lf 125905692565637) (lf 98960878886964) (lf 891795196571336726) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 10469572636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 9371954912317672259668) (lf 942187) (lf 942187))) (node (node (lf 112711552966797) (lf 3359067) (lf 8707601867903835865096) (lf 112711552966797)) (node (lf 34637770711055) (lf 1080976073842098252) (lf 135255768875116) (lf 34637770711055)) (node (lf 130306155323533) (lf 8265105202209998159902) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1130485979371716622) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 1008885487811190800) (lf 8707601870102859120652) (lf 46732801187861)) (node (lf 65424767508503) (lf 8855211853688846254096) (lf 972891875701358672) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 105564793733166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 85222218334230) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988168) (lf 783713201077731358) (lf 9932505108) (lf 10330573028832560988168)) (node (lf 1400987) (lf 6715425574329711493144) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 131953610063926) (lf 778315) (lf 778315)) (node (lf 1040449) (lf 1098969578946330662) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1122313) (lf 3506487) (lf 129752774836328) (lf 1122313)) (node (lf 8486322024707295297670) (lf 954863187500105782) (lf 107763280150566) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 6641602572536254922782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 828747552714588168) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3342697) (lf 8707745983091911983112) (lf 96217938911371)) (node (lf 35737416622097) (lf 1080980471888609364) (lf 972885277557686320) (lf 35737416622097)) (node (lf 62127843418129) (lf 7822230229749414133804) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152620) (lf 137998239596558) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 8707745985290935238668) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 7822284257551779889168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 117659421818926) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443547829) (lf 13154607172) (lf 16443547829) (lf 16443547829))) (node (node (lf 972878684850667656) (lf 963859941058854942) (lf 7674728321559367811092) (lf 972878684850667656)) (node (lf 12953559213) (lf 1080947480969412632) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 116561118134336) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 138004547862576) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1106053) (lf 3195149) (lf 135250333057072) (lf 1106053)) (node (lf 1286299) (lf 1144003926154002462) (lf 891794097059708948) (lf 1286299)) (node (lf 864795044384964764) (lf 123155503644696) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794717) (lf 7896161332227578953792) (lf 794717) (lf 794717))) (node (node (lf 9740205138888510980100) (lf 3391803) (lf 138005084799080) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 1144014371850010678) (lf 13153894448) (lf 101166211170440)) (node (lf 40136939708425) (lf 7822194193255813709854) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 936833943771676680) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206245908618) (lf 3244399) (lf 891787499989942280) (lf 783713206245908618)) (node (lf 62125695672337) (lf 1144031961552699459) (lf 1071965570347876400) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 7896026213243641315372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1107970730014720014) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 918817891968114712) (lf 1062926485121990668) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 9664266256) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 8855392014166615818286) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 13959913552) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3375389) (lf 936856485035114564) (lf 872488965)) (node (lf 10551960965571011592206) (lf 13087637548) (lf 107762206408726) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 8855148809891132719132) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 15033172040) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3211591) (lf 7969633025762309292040) (lf 13624254603)) (node (lf 26941055131661) (lf 1008911880586788928) (lf 114362363281476) (lf 26941055131661)) (node (lf 57730333745161) (lf 100066161770526) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 738675560435449868) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 7231763265011608305676) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 7822104113566684741648) (lf 7969885260326791331908) (lf 31339638579237)) (node (lf 16309182611) (lf 7896125292435443646508) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 891797948303196180) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 783715955829489692) (lf 9530310670) (lf 100615582834823)) (node (lf 12953526453) (lf 9372026932528314974224) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 8855301945472603127860) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896665) (lf 828752501791981604) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 972886381565771846) (lf 13221601413)) (node (lf 1351717) (lf 1008901984982138926) (lf 7305739397988488773654) (lf 1351717)) (node (lf 565315) (lf 100066027552796) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 123159530176596) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112709673787531) (lf 3424597) (lf 9127198728) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 117660831105096) (lf 129756331606096) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 1144001175227007006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 137998105378828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 114358605185036) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7526983229984559317008) (lf 936857581124190278) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 7084360467899201519662) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 1130494776001740822) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945346069) (lf 963859940924637212) (lf 8781623034677966864398) (lf 48929945346069)) (node (lf 1548467) (lf 94568200896536) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 105565330604086) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800687) (lf 891803996086911014) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 1071971070926241872) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 954862087988478004) (lf 1062931982680129558) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 8855355975473992138780) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990885) (lf 698134917183275016) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 972852292208689160) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 15033720928) (lf 1062939679261524004) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 9372026940224896368670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 1130494775464869902) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670547) (lf 734172511369134104) (lf 8707610877302113878028) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 7822203192758487072784) (lf 1107999865462128720) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 9371810776238875213870) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1130537656955863062) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 864780749256523806) (lf 118757188632596) (lf 101715094462601)) (node (lf 4362575925) (lf 7084369463003828371480) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 8855401025763917086774) (lf 1810635) (lf 1810635)) (node (lf 7584096321) (lf 107762541953072) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 891813891691561016) (lf 1597573)) (node (lf 1286173) (lf 878297596391964716) (lf 936830093333495828) (lf 1286173)) (node (lf 4362592287) (lf 8855392002071987912728) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 8265105220901695832128) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432583) (lf 3350935) (lf 1099008061853302892) (lf 84122371432583)) (node (lf 12349390984) (lf 918839882200670272) (lf 852016) (lf 12349390984)) (node (lf 57730333745223) (lf 7084333437505344225310) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 1130533257969762312) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3195253) (lf 7969930263337716285448) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 1144037461594194016) (lf 1071971067906097200) (lf 11216124835161333661712)) (node (lf 132505178579089) (lf 7822284272944942678060) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 10403086356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650343447) (lf 954852741401444376) (lf 82472901722126) (lf 30238650343447)) (node (lf 106115288719541) (lf 1143993478645612560) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 9371909855430677545006) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 1269864) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 107762542248004) (lf 1409392645)) (node (lf 122606218043535) (lf 1008913530458210348) (lf 10067181590) (lf 122606218043535)) (node (lf 17114325167) (lf 94568469331996) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1080980466318344264) (lf 8523603999) (lf 8523603999))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 7305577260705321746440) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 1144019869408149568) (lf 130855037943876) (lf 59926403915789)) (node (lf 13758980235) (lf 864777994706092062) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 137998104920076) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059469) (lf 3539325) (lf 81373255860236) (lf 114908697059469)) (node (lf 64325255864341) (lf 6346382602065745772560) (lf 9002902928456405270596) (lf 64325255864341)) (node (lf 48933972254741) (lf 123156845821996) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 972862741596012564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 882783596853985294) (lf 100615985488007)) (node (lf 12953526425) (lf 85772107743256) (lf 12953526425) (lf 12953526425)) (node (lf 48934106505241) (lf 7822338320538517733428) (lf 48934106505241) (lf 48934106505241)) (node (lf 16510779608) (lf 972867689868099620) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 1062958374113345606) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1144009971319816227) (lf 7305793441184017317910) (lf 12148121765)) (node (lf 1614019) (lf 7527136358968959959068) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 139652339056726) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95117487743109) (lf 3359063) (lf 114358336749576) (lf 95117487743109)) (node (lf 1433647) (lf 13690830915) (lf 130856380121176) (lf 1433647)) (node (lf 114912724082829) (lf 116558836432926) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800392) (lf 1130534357749841932) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161436819) (lf 10939924496) (lf 130851279847436) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 6641602564839673528336) (lf 9076734941847163109446) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 7084369475098456277038) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 882790749182656534) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 1080953531236483100) (lf 6789077440436839301140) (lf 31337759285257)) (node (lf 1564851) (lf 7084333434206809341976) (lf 1564851) (lf 1564851)) (node (lf 14564368537) (lf 8855301946572114755638) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678942) (lf 972868789379727398) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 1130538760359821392) (lf 10134610055)) (node (lf 11745419399) (lf 1008913530995081268) (lf 107763145932836) (lf 11745419399)) (node (lf 1630279) (lf 131951865233436) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1130484879457419272) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3195235) (lf 7305739390291907379208) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 16107044931) (lf 8707836071577133973542) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 95669054717996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 1130511268139532302) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 972854491231944716) (lf 99516071190661)) (node (lf 135802102669463) (lf 810727102596153360) (lf 9003074076237361938520) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1008901980485648430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679253) (lf 16845684774) (lf 7852679253) (lf 7852679253))) (node (node (lf 119307280490633) (lf 107212987498526) (lf 135249863294996) (lf 119307280490633)) (node (lf 4094074925) (lf 105563317338136) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 918839882200711232) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 114359611818032) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 1130522266074546232) (lf 1597575)) (node (lf 121508719730829) (lf 878307491996762156) (lf 8707836061681529323540) (lf 121508719730829)) (node (lf 8523341879) (lf 8855446045267516456984) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907717) (lf 3473729) (lf 1130538762373087342) (lf 9731907717)) (node (lf 11745468587) (lf 13087801408) (lf 16509747248) (lf 11745468587)) (node (lf 57729796874309) (lf 8264925058224903012382) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 698136016963354636) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 3252619) (lf 9076734907762302648328) (lf 44531361898505)) (node (lf 12282405043) (lf 5756068777307456864272) (lf 1108004263508508720) (lf 12282405043)) (node (lf 131955422757008) (lf 918828887084433452) (lf 131955422757008) (lf 131955422757008)) (node (lf 140203907735727) (lf 747682760227078164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 1080947480969371672) (lf 90169483231246) (lf 47832447049751)) (node (lf 12953526455) (lf 117657408552976) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 7084369478396991160372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 16846274670) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 1071964473856475204) (lf 4630683653)) (node (lf 999903581552459918) (lf 864786796906020910) (lf 135249997512726) (lf 999903581552459918)) (node (lf 4362543153) (lf 7895990175650529263644) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 123158993305676) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3391821) (lf 82472499068936) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 112163272884296) (lf 118760544075846) (lf 90673421238057828838834188)) (node (lf 59928551710789) (lf 7896071241543333707806) (lf 59928551710789) (lf 59928551710789)) (node (lf 6912794663) (lf 1130511268005314572) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 734172510832263184) (lf 7231799293808627335180) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 85771570872336) (lf 9002947964452679057476) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 8855392013067104190508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 1071941933398343700) (lf 7584210993) (lf 7584210993))) (node (node (lf 7895918115861830975622) (lf 85766739353628) (lf 882783599270068238) (lf 7895918115861830975622)) (node (lf 499763) (lf 6641539518842936737816) (lf 499763) (lf 499763)) (node (lf 53332287234073) (lf 123157382692916) (lf 53332287234073) (lf 53332287234073)) (node (lf 16510550200) (lf 1071946881670430756) (lf 16510550200) (lf 16510550200)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 1130537660177088582) (lf 2617319431)) (node (lf 15369412773) (lf 864790095440904244) (lf 8707745990788493377558) (lf 15369412773)) (node (lf 1613893) (lf 8265006121918684200988) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8265105231896812109908) (lf 876647) (lf 876647))) (node (node (lf 112711552868493) (lf 3539287) (lf 130851011411976) (lf 112711552868493)) (node (lf 61026184060967) (lf 954875284275494988) (lf 16375513192) (lf 61026184060967)) (node (lf 121510062301381) (lf 139648580960286) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 1130538755796418572) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 954842291477438480) (lf 7305649320498383061004) (lf 29139004497941)) (node (lf 65424767508531) (lf 94567664025616) (lf 1062958370959196230) (lf 65424767508531)) (node (lf 134704470204565) (lf 8264961095818015064110) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 936833944711200790) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10330428896601853558792) (lf 774708756708950046) (lf 9002686729286012026900) (lf 10330428896601853558792)) (node (lf 1466539) (lf 8264925054926368129048) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 8265060179407863906358) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1071975468972752984) (lf 13355901063)) (node (lf 15503515783) (lf 864791194952532022) (lf 129753378816036) (lf 15503515783)) (node (lf 126458200121538) (lf 8855446047466539712540) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925315) (lf 16845438984) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3228009) (lf 7674728314962298044424) (lf 87420906365063)) (node (lf 35737416622125) (lf 963886874261880899) (lf 891813885987192880) (lf 35737416622125)) (node (lf 44535388905489) (lf 6715425585324827770924) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1130517865209397262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 819738699561877528) (lf 7305793435686459179020) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 8855256889685120040976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 7896125293534955274286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662549) (lf 12349300792) (lf 16443662549) (lf 16443662549))) (node (node (lf 972861642219094152) (lf 10603749406) (lf 7674674278363839266836) (lf 972861642219094152)) (node (lf 499757) (lf 8855301930079440338968) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 1080969471201968192) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 10402725936) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1130537659237564472) (lf 1335443)) (node (lf 990895282651873420) (lf 918828892922937388) (lf 9076897043945958047764) (lf 990895282651873420)) (node (lf 12953575607) (lf 7084261378811794538524) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 963882476215304264) (lf 14832803997) (lf 14832803997))) (node (node (lf 1138699) (lf 3227973) (lf 78074452492296) (lf 1138699)) (node (lf 15772016811) (lf 954870336271843392) (lf 118759604551736) (lf 15772016811)) (node (lf 57729259970569) (lf 8855247890182446678046) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 698140415009931276) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398541) (lf 3187075) (lf 1062924286098735112) (lf 44533509398541)) (node (lf 16308953267) (lf 6641512492847125954576) (lf 7305793459875714990136) (lf 16308953267)) (node (lf 16309199059) (lf 1008900880974020652) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 828747553519894548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 1144021517937393688) (lf 107761669537806) (lf 118207768879251)) (node (lf 1515703) (lf 8855391997673941401616) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061472918) (lf 105565196386356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 16846340214) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 1107993270875504708) (lf 11074084997)) (node (lf 1351843) (lf 918841538044854318) (lf 738672809240461334) (lf 1351843)) (node (lf 106115624304824) (lf 7527082315773431414812) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338137) (lf 8855401037858544992332) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 7969669054559328321544) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 116559171977288) (lf 134153707094086) (lf 130304812884133)) (node (lf 59928551661581) (lf 918821190503039006) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 1130517865075179532) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358941221000) (lf 774698305241579536) (lf 9395634188) (lf 114358941221000)) (node (lf 101716973625493) (lf 6420178585559972954128) (lf 1062957271447568452) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 9371909854331165917228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695729) (lf 10403102742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551422750854) (lf 10469531676) (lf 8707800029585975410702) (lf 7896026205551422750854)) (node (lf 516123) (lf 8855148807692109463576) (lf 516123) (lf 516123)) (node (lf 123709622509781) (lf 8265096207105371308084) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 137999849750566) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 1130522267685158992) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 107214463893556) (lf 936831192845123606) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1008892084880998428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942115) (lf 9372026969911710318676) (lf 942115) (lf 942115))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 7969741112153366380552) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 1144026468625399884) (lf 135255903092846) (lf 61026049777679)) (node (lf 130306960629957) (lf 8855401012569777553438) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 10403037198) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657363) (lf 1080953530431176720) (lf 747674507178983436) (lf 86321931657363)) (node (lf 30239992635415) (lf 7084333429808762830864) (lf 8707836094666878156880) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 7822284274044454305838) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 137998776467478) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 810737553727979550) (lf 101165002326036) (lf 10330573028832560971784)) (node (lf 2056363) (lf 7084360455804573614104) (lf 2056363) (lf 2056363)) (node (lf 679963) (lf 139650191573046) (lf 679963) (lf 679963)) (node (lf 8523751489) (lf 1130537658029604902) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 40133852209159) (lf 3522871) (lf 138004547862632) (lf 40133852209159)) (node (lf 12416508069) (lf 954863182198366262) (lf 108862791794726) (lf 12416508069)) (node (lf 1035945575395639430) (lf 7084324430306089467934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 882790748243132424) (lf 1597603) (lf 1597603))) (node (node (lf 96217938911367) (lf 3506539) (lf 8781532959386884407304) (lf 96217938911367)) (node (lf 62126769446959) (lf 1144030864524427348) (lf 107759119401008) (lf 62126769446959)) (node (lf 62128917192777) (lf 7896017206044386557996) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1062934733740933134) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822122132367603810436) (lf 89620398800920) (lf 7969885229540465754124) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 8265006115321614434320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 123156980039726) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 16845930564) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878684850651272) (lf 963857187447791646) (lf 7969876226739257507860) (lf 972878684850651272)) (node (lf 12953559197) (lf 1143997876692123672) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 117660629778496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 130852286480432) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51529c9c44f272553561b094d091fb223c47e86c8a2b300ac013915890071acc2b684728677010c00c80a506760f8a23ec8e710050df635f806d08f90dee1bd83cf06f9534e01d812d293150fe11d943ea9a308f4a6354cf8fa61c92a66c0ef109e203e48b880ea997002c00381b4a993001c0db54c78d5a0184134447788a211daa62c23d028607141ac82690332530e428881d92122072a60c07308f50d463c98795037105ee12a817b069b0d441e3834ca97f185c3188648a97b069431c859aa97705b430f855ca973161423b54b78bd2178c21587d2837b06f48ef81d1253d06f60e781d523cd06e60de8013037152d63ca8552a18b42ac86c8331218952ce0a2817c8e0b0064065939e8e031c143328700a96324ac42dc90d10b552be35586cca95b0a5417254ab8d42097aa54c5470bfd529e05180de84fb10a4216827ca94b109c1ba54a38cfa008aa50c145036d11c62248470a93f223c47e447188e21b42a4ec6cd114b23cc48f88a528f1092e11d8031055e092aa4dc1450305526605180e2a61f4c34987872926154ed610493b50bfd525e12094958d8209f2a49c3b1088519461e483d10881193e32885e30c9d21e648e8878a9230b14166829901c111c6479944d08e1087e103821ea91f0ec421d548d8c6a1922a45c0a301c15226106820701c1521e28f876a921f248448754858146040a19dc33b02f9520e12182990045517602c945ca9030d6c134547f884210eaa3ec0150d0151ee35b9479889211c2a3bc44900ca11caa3ac84512232424488547387960f74161547184821af4340546f84d251b639087fca8d705342bf8528a8d31504a2a5467810e210642089210ffd519647b8867922e219aa31c6cb28c3099ca2fc72111e5218e48f8862917f513445f545d889211c404388a5123e1ff2a2dc0130032040aa2cc53528af24a4463c91d118d51562279453808211aaa28c6810f7a1d942ff445b888e116aa27c83f289b247c452544b8476092aa24c0690139511e176871ea8831ef4a205445888e1a2424b845a81830304a21c809108551063b085fea87f0cac345803504992206344849b0d990e2e1c5884b123e2202a1ec14502fd03a631d84310fa90396072800901d14e562149394a8771eec31b87a30fa550e61028415031e08a22ecc4250f761e2c3e94235841208d2265c6332871131626285d9099550e63dd84250fa915ce2b98e658fe620da222c4451c2e1f6470a44458fc61f747324187982e1f8c5fa41818302002c0c34443888a0f1422154378096119aa1ac5250042004c2cd85990d7e11eaa19c7ff0fdb00143f687eaa8631b6c259542f814e133c071447f80ee11faa16c7bb0f161f4c2f6876a904b2474412447f88a2165435f847ea85710bc3eb54298e6a1a9c36754278d16092aa02c4512809509635d93fea8470e843db455388561f422a2c5450aa617faa10c31f07c5507e30e84eaa83b1dfc3da541b862e0ddaa0cc04b0305505e0a281ba8faf1eec3eb48839212220aa0ad4150236016494454158236015ca0a927a88f3114423c54158d8601449ff5413889e08fc0268022a807500c2dc54118d32137c232540fa8161b32a06cf031e0217faa05d40711e95026350804d08d1228647388a0a80f248442044798b0e11e2a02c58708f921260a28049068a060a3f8c7f1109102be10680aea80723e446dc90911b550062288478a7ff114423d53fd8d764fee36182eea7eb11449fa4763a7a23ba219ec33d0d3e1d8c3c153ed8c5234ba419d3ed10654fe636b871ca7ef1eec13e86bd0d821f5a9fac6c308f54fce120827ca7e305140da537d8c364df29f7c40504394fb649888e8a7d705dc0b38022a7d3058c0b88022a7cf0a5c179421d8c3e08729f2c45108fd4f8e22886c308fd4f6e10393daa7c30904361827ca7bf0ffc22053dd913e202648b8808a7b3081c9ec4903922e240a439c61909cd1fe63fc8872913b248444e48cf9262233a46ac82911d52166493885891a7233c49889228fe71fcc469487d91aa23b443e53db8c424f661ff821ea7af22844738846a6ff18849bf53d590de247441547d18f761f429e9c89d124223d29e8c209041a040a9e7c6d70df94f36437891d12514f2e14b82eea79319bc33a871ca78f198c332871ca78b0ff421d53c3875e10ea9e0c3a527054efe06d821ea77b090c12283e2a7770a5c16453a3a7462e341818d20a733102c9cc47f58fea206409353b9912620a64938828a76f093c20082c2846f03fc11b53b5829a08d29d9c337112621b6493886ca763114c22a85fe929b25344a58022a75f146c2b953ad88a21aec03b847aa7571ba415a53a9862e4e9e14b840107c54e96101861504214e8e182830916a54e86201816b26e91fee3fd88cf0ae54e7e10f821b0806060a9cec40d081635429cdc2e507820d9a9ccc31306cd4e5e1ce81fca72b08240d18234a7271a742354723907e1c8648f884a82131c843368722820f041c008810891331fe444c4861921a218242fc93110bd4e460a28022a71f082411b538d8a3a15729c5c255051924964938924a71322449c3c931106520ee476883aa70b0f1c1bb43a387464e0e1fd843aa7031004162537f840e03749bec405043d1fde3fb882ea6f7080c05a821326f3049c9bbc829124e205210ec20702da08729bac2070439) (ReplayFast.packedGroup 6 0x55acaa9558189765112abfc7b90ebe1edaab5c0692acf5004aa0526ba32e49c4935926d10ab017c42a555f8d3211a2aa9d19724ea49c4936805f284f1aac3a59426aa8349d42459270aa5b030c011552181362e1aa8bc42929ef18d49c754db8c36100c10f54d98c36086aa31c6330c32193242ad47b0d6e0b54456885504cd509ea3c944d11e61b3a9fbd3b12abd0cee106833aa73f081c9cf537b87ea4dea9dfc6ad28c54eae3429540a7331ab4aa949318412559a493c6af29ed248612093f6923f0fdc9d5491d889e55aa48cc48f2a8d245e0299550921b1cbca90490980ae53ea47fc44f29b523b603295169007112440148e780ca54b2472c23b284d08461018210844b0814112422b840a08aa471c621277d092611d8248849b08ec12642138406084a10ac2030429117e223845e91970e0c9cc422d840a08b2114c2050451089e102822684d708f41354263847a098a239c44908e5099e11e826684cb08f41324237885a08da44dc49b29b121fe44d887e907b226c41e4831913620c245ec8ed1195223e47688bc9023223c4084805911e20123f7c8e70fdd22ae47388aa9177243445d48b3921a22ca40cc90d103121be48e886e9117249c44547e9924e1fa245bc927116d2236498888c90eb24c443a48e192122462460c9171181201e4908806800b247c00246d591fe1b522f0c8e50bc1237e47085e091bb238c2f0488d91ba1782445c8df0bc10f0e44683c2911322241e1488791160f0a3f4c887078500163f480048fdf1fbc0025527840e549aa8ac6bb08ed544602f9514a97f16fca5f54fd80ca53f2a60c4912a2152ae22894c084fb090413e5487847e52aaa35c7bd290d092e347824a88ab1154a35547b80ca51eaa18c453286150de2279436a78b10849e2447980ee11e2a08c44f2821501603b9404a6fb081c9be4151841605423b5c7bd0ed50a8612182a08f9f1eec3e747d38f761f4a3eac7bb0fa912ce22984b28433081c10c421b840e086a110c2070441097e11f825e88cf113c233446d889e11b2370c7bf0dc10c8e12283228a5311542944233841208ca11cc209047108c6104823088d3113c2344465889e1192a1dc42b287503a63dd80e8a7c301e49f05409889e5022ab5c4db08d154fe1eb83d106ed531e28e8596a987066c011491b81e6008a48ac49b1235195636486550e190b363af87a484d31ab411e956b04d10b1e16383c905991fae030823d2a7e530ca63465f91ea23cc490891f0fd62454002865f0f1155f605080f0a9b300dca6c557b82fa006406f557980da50921bec4510b0a0df2a76d4ed28f1138634c84e0a753109c9d4482f905e0f0c476888caaef0c940c14855911e2152abac5e50b2d55ce25784eaa8c308f4a1482d728c1207e3ae856d06c2207aa31c23d05ae1cd4a315571a8be1b2aab7c1bb00320412a15c637285555b60558104923700dc44093d329b1207e0cc87891236207aab5d45f0d9955a60048104a93b1a24355949caacf090413e82308e0b188438254b98d7e52e2462c92711895366223868929b15596120828caac74ee421c555588925552ab0c07727c5557ea2085ff029a14a2a54c07927c515562aa94a888bb111c22e555d847a09a2a75c23d0d5a53aaaadc6ab28f153de11e951505be53daaacc10f010d525603a824106e65252aabc02903a20222aaac56908e5554e3a486cea9c708f4a7155518d5a53eaaa7c0a70bfd553603993e4aa971a2435387350d95552608d8086aa8f1a1ca5755458dae1beaa4fc805293e1b2aaa1d49f1009550639f86caaa7f050c0e3819891e351b4042458b8b22162a330c8550cc2223c47845438a8617faa62c061298954f630e855c88f71144036847a92032484480480b923e202a483c917120d5486156868d097e5482a9dc84b061554e600c810a90c708f443155378e1a54d642a888f1215244e42a8775111e244aa99c6330c9953fe2a794fe910b24c444283c2aa63109422054fb847a53eaa97c6750e3d54b61ac94fcaa5707bca94c03d0139158e3c4891b10a9157e2af85e50ac51ace03286b288d7113c235480f81e2203c45455278c3e086aa92c6650e3d218e133830d1097218c425552387920bb240dc91f103553ae1ac826889c3113c27046b38d6653aca40c23d2901548636986ecaa3f0d0c0c0551d82860662a8dc6710ce6008aa8cc2cf0209545e2248361100653f4a75d4eb1155138602384e308d1134e27084d30bfd162e2c585feaa2b1abca3c55138f161a02a88c0590d65246e447891a91df24844778660a9031ad4a40408d8dae1bfa045c08b00020232a87c447005a1172a86c6d70e3d542e0f19416aa130a8c37f54ff889e53faa83c8291069541614f83e2aa0700b4a295501847a1ad41b08268a9ff012c23554fd847a1adc134546f847a07241ac946f011553ee16a8266a9f30b3c08554f7915653ac13354f5808650f2359c4490d66159c23954f3886253c631d8234a9a323ec36648fd91fa21521c5c359065e0e2ca6854ef8a9e05faa76c89d114d53ae4738852a9d31a1436654e7900a223c45694788b071ae43d286750e4915fe2c1857f0bfd5396a2688f2a9c70b5c1335453888e1a44296845c8b3f1144a29459d8b3a17b42cf54e180f24fd2a6fc5c329bb14742cd54db8ebe1a7434054d98a5e1172a6bc69d0a9a)) (q (ReplayFast.packedGroup 6 0xff46dc831318de392410ac3f30ee6057419b887110de1fdc49482150f8602c437182c898cf598411683fd2cb654c4b29850d2b4a39542218c6707663022633c3fd08821024633888919aa18bcb3d8835105236e41f98c6f2cfb055c108567ba87208a40c88de698cf184430a8c66acf34f3419b5677869e0f5c16256758bba131ab32c6332cdd05e60bc9374845b08b4b30c3a7088559364638534911318c42e2864a910f1084220422d8a1a08b471c44c58c36567a194c329056d08b6698850d09e238a46dc83ef0c221bac1168e4908b21dcc3e1892b11761314058964f2c9908b6b298ddd2cc2395420b8d310dd636e41f783130a1a1c0427886172cca0ffc10f821d016230241c284410842108c6c08cd5052a0814317818f11120f0c44388791076216c1b1822d05aa0ad2b32cdb907de31bcb2686172cca598e3189662accb185c6ee8e550dd61844726878725ba59bc2e585ed2cca1ea422156658ab2157422b81532cca1312b30cd310a1a13c431996671c5238e4637964d1b721bacb30966f1c91598622c96712cc21312b39d661098559c61f7860b0176057410a566f8b9659aab36c0fb29ed59ae30b864aacd30ebc2215667884a4f7ab32d6610429598e2df864a83af59640eb5661917620b2b2fc6bf08f5597625985feacb7034c10f56599052208ab2bc04b2abd595620f838f2705594e1cd8442aca309b4176564f8c364f62b26cd311c7202ec637564b8c36087ab24c0772801591e20f8399087d591640c8838ac871a54aef54a183c25282b20c053022a0212aeec1cf2bba210404555c1828a079402195c0a72301bc9c8563f828a504ab1ec6b704cd58eeaef811b28cd051e0a38322ac7301c4adc553980de54e40df56378056046ca33961eac6b0224a0a808aac671ab402b95852aba0c4c20982e510c2221ab18c6ad0d161d2c365562f8c661f4ab16c07328491a462998690ac571a8448e56298d5a1b32440c6ad11010b76345802b0d5a014c3ff87fd280e1c84472824d122e5614aae831307de0b6c16e888510ae0ad2a97c66f2a5d589e2528652ac031a84b0056258d260cc404288410499555e34a9556ac4723442b75621808e119ab0fc68b2bbd5876350804d08d9586e0539430ac33572c0455617810e572e23e95caac2b1aac249802b2c271a2caff5611804e5172b07c2a107c5583636e82a0ac171c9c32956098bfe05242945607892652bab02c68b0d4e1cd436395deaab3009c0299558ac07161c9f15601809a11aaaffd49f010d57f62c0857b0bfd534623e94d0abf711f447d9428abf3153ca1b55f78d4e1ccc23855938096564a48ec0471239237645d88dca9c71ac4a7155f58d622422af9c32d2be557ae3588027021e57aaaf9c693049957c63578027023a5172370c4ad0dc157be18b8378abdb1ac402b81172bd70b7caf4c08728da099aab4d5690139579e3a5848b0d9557960f49448abc7120442a55a9ab52116aaf0c067025a028ca8c55df80620aa4a2555dd806e0cac12655db80c20d64aae55d98b0e5642aebc8c711bd575618594650ca5574e2f1859aaba3198c9ff55cf88024eeaae6c19f02a11b1ea0386c6ab9723ec32955c98bda1922ae3c52f08b9218e02e82d50d5a218aae2c18b00092c8e5c58b2303222d12ae1c3d10591503ea1f868b281d57062a88182ab7f05acadec4030c424dd2abbc0390d161b2c47a889d280e116ca2584b50546534aaabc03908ba09342959576aaa71ab4aa944ef80ae555a274c4e90bce13baa8cc6b700ca1c84a8c8266ab771be43aa55b985d6562e35e93f29237051448d94a08a97562c91d45438a96150aaaac0632aa956de20f843cab6b222c475480f80be544416c880eab670c7ca3555b1853e1a02ad7c56b0f111b1e47a86c6ab5b155c23655ab8cda1bea052c6dd014a0a82ad4d3d30d8d569eaa09582ab4b108c220489f913e48ea9eec68d014200cc15680bf27ba116aad1c559030556860c78dd8a7934f243d2559d8792087aac4c6870d8d53ae03094eaab03185c2ad5553aaa21d2cac446cfaaa21d2c367554191e649d6a26947a8d9f1c84367526f886248e631d938ea32f18642724dd391e652ba662c6d711fd22a666288a92a82554c6e94cc5a4e6554c4549541232e331491c526b8d0e1b3291dc0332b0148e603593e32476017c91c51918e96194a6e9ccc523211a46348845c998b49ac5fd4ca3994633140c78dd29947064c0c88ca2a4d738940c981911ba25674660523f832611ca8cbd5912a8249aa8aac689277d23062f7864c9153465cac8954122aa00ec938805f24e649d493686ab02321d2ca3c88a9289a230447985072b061b2c25a923f24dd567e1ff9374a84f108c118523f8d0611a291cd23f284e48e2acec4290461566e18c8150ab33188410d55978bea139a44fc8c1113d1b4641e85e08d9f23cc329c6d10ca61b3aacac635046554860a1802f01421fb28aad27322aa5504a9055938aae4e4aac8c06d2801559e31d8238aa8349ccab3806d2a81563e011958d895e02ba7d6cfab1f5a17fa8aad1970232044c8aa558ba7a6560aac4d45f2b05561eac18689006e23d444e845caacf559c939555180ba5542ac2c6ad04cd560e34486caaad71aec9f248bf91e61b22284c6ab0e9651e445f8508aaa7554c9395385a70a10f2aa9c0692802) (q (ReplayFast.packedGroup 6 0x8341048f34920b17ac2fe8e8d008213b41e583dd0592117c7ca872f0da63b241068209120a1a3c12588431206219c48686ed209e30b479a8eec985b0b64088830a920b010410682091f5212fc67682d9012e0404771445f9f2a17ac2fe820d0416504c2768e8d07960f74164872f009200fc106820b2826009412a8fb3055a117c73f8f23023624147e182d70d62015c185884b04cd2416106820b282609fc805902f039e1a9c48293ab2a8658d2482c3d307b2124c253902320564f849f186c3280a16141bc445f855a081c25f868d121a30b467d89051142116c22f815d1cda127c7984fb38e5e1b4c01f820d0416504c75a8e670d1a3ecc7558ec50d4e5d0a7d9c2d70d62015ca9b82669d933eccba38ec89f670aa41568fb2a06740cc16c82d51fb140ce2fe85f30bd617e477282d728193fee106820902153a361e583dd059217f410585eb041a3a347fd8ead29a23e8c1579063206613b2831cfa3055e082c1069063097e3f9c22780230cd611a2a68cead1ff617f410585eb041a08fca09802309da3f9c22884bf1fd62adc2428ff6a0fb3f0c16a8eec9d1b3a341e583dd059253442fe820b0bd6083483e82ab055a3a9c11f9413004613b4b9f904f15a15cfe15684511d72083410582ab1d4e504c75a85eb0bfa13b475583dd07a65cfc1768e9705aa1bac51f573f80ca1adc77f8e67005a121ca7cc20d0412042c9e882cf021a57a2847d46d010d41f61e583dd0592288a831c20b041a287c5108022a09f413c25e84b91d69413e75e84bf204d288e105820d1446289e5138022a067113c51180229faf195c3644eff82624f42746c3cb07ba0b24105820d1d923a34011823f1f660aa45114e8d87960f7416494d11fae3b241068209089e1144819904f00661adc0328e8d1f660aa434a944b1dfe20fa746c66904be3a3483e4eff8e4253ec13394f91dfd3a367eb8451209e019435b844f206612143448e8d20c622aca3c506380ca1adc106820910a623ecaa882672bce3bfc16790631e6b04c40804e8d889e40cc228904f090a3f5c03280331d1a0a3c08d833f0682021c79a908f0ffe227434854d1841608341208023089e1144ba48ec92066413c019973f1f660a04746907d0236127c02c86ab0d125344043573f855241f4228904f089e5cfc81957498bd617f422784ed08a25d24155868f14425d3475a8eb900723b1439f86ab090a5d3e36388e4ae9b113c01884bf205e0aac228844f20461a3c39f86ab11ca5d2ea0388f50d915d26228844f2e920ab451084bf1f52408c1408e7f205e124c50e57498416081c75a8eb91d4e1a3413f82811d62399c762802d093e016439f86ab0d9623d447d889d08fa1174044852b0382073c0bf8e9a941f082c1068a0f141a008aba3c2ab1d4d5446106820b28263ad435382412e86008c2288eb9090a544414086cb1d2e399c47d802d00b211f40439745821a4f42ba1c20d0416504c75a8025007e01247338e9b093e1b2c47d847d2e82073c13f8eb0ae830834104808b2c8204340818e96ae7f121450e42278322089ab9ec0bb04255cee136839d051d5ce637786f50d015cde34c86970ab15cd643c8894ae671efc36d85feae63090c12082ecae5f1824b3e572d835a06c4011572b868a5c1ab94c29d05e51396227845309c95c9e304971aae4b10a40d18230ae4718e40d28232ae4318e40d28234ae3f10a40d78230ae3b036c11042b98bea17bc2cd42b385720ee415956fd8b865bf2b8dc3f5016a084ab8cd3332222121c9a3408d8e9e023219cc2ab06715c5e13682f0ae2b18343b987c328ae5c32b89c54f09cd5c4636c84b2ae1f15f42ff570d8a3616a429c570b81365afab80c3e905ee5c02b84c09b027d5c1e34f825eae0b10bc17ac7930c6e1f4a178c2f507a20bc2b81c16d2a4d5b8620196e0ae030a5415a56ff8e2e5be2b7ec16d0ab55bee31996f9885e1f52b7bc61b27415bd606a821aade71744b4b56f1884a4f02b77c773066d5bb62928150add710849e156e9ad8e193c30c8516adcf1084b72c3b32d955b8e0768b86adc305ac10c567187ea59c43b98831125e5b22b6fc1492dbb1d9429456db86d601d49f856d9874e10fab6bc7950fa55b563f4887706c55b4e1ff967aada30fecb2353cda79a0cd2b67c50b28c5598e30b9662ad9b09b417756cb87fe10fa9edc85f05c921ae06a93da8bbf0cdc4358871110a22f42ef8538ad931bac30887c2ad8f18cc32556c58d3e1ed2b61c71729695b061dd8336ad7f0ed414856bd8ba2193ab5dc6310c995ae613c94a4ad6f1bdc3788680ad6b144c09f56b38a1a5972b57c0cf2d5d5ac61278346ad5f031401156ad8bde13aab55c4e72d531a6423556a782e61572b52c61b26fa4dd402180c902be008ab51c879106d5a8634e8468ad3f186c9ba569d8e2e10bc177807105e55a5620296948c9318cc324569b8a420542b4cc83111995a5e288864ead2b186cb2d43af875e024c0fe569382d60d2ab48c24f06915a3e1fe8886ad1b14742cc568b8c9e08b6288822c842b185410a56898c62171c325568781260a42b42c5d12d07145c327487b90c221eab40c6f901ae0b229e4c6b9279159fe31a9394acf7107c1cd843eacdb10b4b364c678d7e11da116c22d07fa594c63386010c2e186c221844107a25984b3d421586260852b3dcddd0702) (ReplayFast.packedGroup 6 0x12474d976b2e8221940e0976daeaa3a7abb5c7ff08fa227447d86912a96560c7688ecd0d521ab436b8ed51d561d7ca3857678416083475c97690d560164a098eb5005a3ece7d99582aebb048408d8ebcabf739d47b9975d2bf6046c75155fb817a1d3c3938f730bfa17cc2f585f92ece5da4afd8fad2c0a4142afdc0270e4e0164b0a80872bf63edabb4cea71d72585602c9614aecf02f43a78f7304160834a0997671d6a3b3475c802d2a9601647d95767841a082ca0987272ece40dc82886ab2ec95d9e106820b28261c9c3538f7d2ecb009cac188fb08fa5d8e04380591f055d7605e874f2eba3dca5bcd3d11ee60f741e583d307b20bccbaf8b6120661b0c9f993e3280a16141bc827f072e0b0c5bc82f716a55d7e08a811b1d2d5d7610483dd07a608349ff86c305de042c8198d68aeb701949df54538142044440749058b0a4f92027cf730416083402789051cce39fca098e792c3e5814a038e9111ea083410594131cf21a2ca5794251d0524167be8f73017a0f7410583cb040e0834a0982c3120a3a9c345802b28a623d447d940708fa0934ba083250382072c0e88e9f1d36547e02594b2a8a7083410594131d4e1a2ca1494af1d9a509475c4905920a587ca039762920b046c106820b28261a64482847d11f6194ca14874b1f6e49cc7b2c4d901192416013820b041258d404381c103aa072c02b8fa71e8624147d04e939daa3eecb1b960500ae014c84a8fe1121a3c1a027c04f1ee50db602c8472809f013c1a1c47d11f65d82027c36d2eb6013c44e9762809f00b4344845711361174a29852b1eee0d0c08d9635010e07040278057040e3f74a8f8f16809f0d0c08d808700b258d40e581c104160834120827f1d263c9c027975c9d27081c1048e928687081c74d8ed1068606040e081e30112015474f4e93adb606041a18f649cfb082c103804902fd0db6bad8e671cfa3a4c35286a70d521ab47488e951cf60db49f9963904fe0b3c7348e7902220aa43a495d49d2700cc344820b040e1b3448a88f51cda2274a03845d28a6590c2958e931cf20d0c0248184aeb71a2410582072ebe1b3448a88f511f62274a03847d2eb6399c73680332c861174a298e790a563a4c024834503095d7ebaf976391ea5d863a48652aebf1ab4355820b041a2274a03889b0e92194c47d847d2eb6399c7418e7b1cda590c1208e7900925d762288022aeb700b40ea96352e815d6636b9470aeaf08fc1208288aeab082c1048587036d5d4e344868b1fce01347d157518d521b32ba6c2590585528e105820d0cf6528aba4c6992e8b1364234551b84160834a8d573f8cda1c0aa88c2510dfd1ca639486c8a93f2014b1a40bd817a3dca5aac11f09762d52746c0b71a2d02f605e8f9290cb01540e1808488bf028408880be817b0f2c1ee82c91d1a117c05e8e7510ca01047be85eb0bfa010427682ad097e509468b8ec99f0612147c74869812e2d5408f8f8690cb00947338041007e3ad47648ea71d8a1a3439f88e5280e23d4a128eb9090a1aac36540bd9d46117c746802507960f74164811b10ca016405e81551df63fec16782eb1fa61adc13394f9109a121ca03902f049601347d8415580b21cfc34284930d5657fa05ec0590892046c15680250142527c434902f009a012c7d88f310476092c41f8843108e0014404847d017a055404248698236121c434549f8e7e1a1424986ab293e5562432c025284a046c156904b0e7e54443ff884d10ca0c2c167973f00963c9c7fd8ef12aa259047e381c3039e1af49f98f532e870dac807573f8bfa17ac2769023097e127c68b55118d0a17f410585f30bd617e4106889d280e092c7d69413204612fc24f845aa7bb1294b16904aa09f1b9c681490d841a0824175810a90d312fc9ee445f87ba0f4c22f82f3059e3a341e582c9041a08244349511004a413c397890d1cce010401f8eb51d923a9c346830b289654dea038864921b1cbc156830b10ca2404a03890d049654dc02680411cf154de73f803f1f51413e2fe85eb1d9a3a44156804109da40dc25f809716a921a61ee83d308be0bbc17982cf1d1a00944348ec9209e1a3ca25884310ce54dc3a1830aaa6f0f741e9974505e521a61ee83d308be0bbc1798e8d041a08244349511821a040a434c049041a082ca0982cf004a0824a9b97430e5e5444b9f82ad06162194434890108fa24340428f230382070c0e78f4f20165d1e1b594caae7f3ad4243973eaa231cbc106820b2826021c3fe8801289a219c18582ad1d6a1a34a888ec4ae870b3c7669037055a420439f849f2ba954de106820b28260164b9f953720c64142b9fd0631d7154de39782ad06162194480890d2046418e36194aaa09f00942fe85f30bd617e47648ea71f6e046c397904f06162194434890108fa24347d4804b1e265344042805920c5534610582090382073c0e18fa71e8624161b581b488bf117c4828f6aa0c752ac7d6504f8d4a1b0c7d58fb100b21a1424995fe9f67550c0434905920a117c7ca8ec90e5e092c4218867185a0834104810b1dbd24164828e8d08be3e5476480251d4e399c347944b107e1c847d98eab00ae538a7d9c72f1d4e1a3c012944b280e23d441f881b1d8a1a9c365849f0926129c75a8eb91d82012cb0193e327c23a6c74f856506a63cd602a81c32a3924164828ea299db)))) (q (q (ReplayFast.packedGroup 6 0x17ac22784e7001e3e1c7b98a23156e39a61548fa89ccf3e1c106820b282617f42f584e7047e013c01f80231ab63a8c106820b047e00fc01194131efa2ade25d8481156d356e2288f828a0f1ce42834ceb9e5e075478f48f1810e51b4a7141f180ae23c4a71404f809e3e3a024c20b040e012419f81f102f9316e1778ffa9703009c0168eb496db3df42438f8296a32db45ae8b5105f62e025aec2f705fe2d725b6cb4d16da0c145af4b7999d635c41828d5a94a71abca2e4801a88602fa11dc02b004e3a9a02dc487284a412a027c0bd07ba082c1e5820d009e016c11d880128260b0c7494801a84a200424f84931c41200674184851cfd08ee05e805b0dae013c7b983dd04160f2c1068a4f0d32504c161823b1cce39e474382a90062587c24588431d062024b168e6908be12d4381423b87960f74106820b009e293ca0982c300b63dcc10484a7094a124cbae905d1d7a4564939904304760aa4b0f962d2ad620fc42381391dea161c23e893f167a02840298f572b8a590202dc04f0416083402d88012826293e527849f094a409a527ce87092e39fa400c05b009e3dcc10682091002399c7488e791d0e1cd4154961f023e210c4338c2d061639a4167813f02012006105820d094e127c25284932eba409c82e8ebd22b2419c9399043089e1cd4154961f1086211c433847d06160b5c7e582412c06008c7ab804b10ca3caa02dc04f1ee602f402d8801094e127c2498a4f1d823a9c75a8eb900561a6426c965708ca0d0c74d854d2ebe3a5c76880532c4a07040e1976c949f3d0c32fc5fd0be617ac2fc8fad0cbe4142400c05b1ee6399c7488e790cbf1cd4353868b2e96587a02dc04f1ee6082c10694131002399c7488e7f0e6a1a9c242849b1d063a241a18e69041a082c11f84510046012473680a1282639fc0198689088e52e423c940127fe3a5473885650d86016c0a18e7b0d920d8432f490581762d32400c20d0416504c11f8f7307ba17cc1e984a7093e124c8158eb5206e408c013811b08a2008c0248f2306860bcc77680a100a60b643ea8451297211e481f8f4f0f8e21940a18a53149e50ca1a1c3dd07a60834104810b27f652aa027cf73009e39d44828c5b004e046c1a18b791b5220025bcc3431cea013c7c583dd07a608341048b7927fe1b0c177810b02693be67808f371ec2245c0a181c31fb206641a993f29cfb014c02a8ef9280a3b6a400c11b004e0834105941304124144811954b0d1223d447d889d08fa1174b1a80870a56070402b80551cfa3f1c7a98f27036a073cba14343809e24141a18e751ee6316c05e949f041a082ca098e210d121b5c08d80270d3650943a497650d4a1ab438f8fc7059e0bac77895590ffe200444e886708b60c2c25a95089c43509481143439cea3dcc027890518b6046c01380590686021a62dc20d0416504c7b98ec11d6a388462d8ecc9c433dcc05e87351c425daa62dc02d1ec924167b98e75120a1cd462d8ea71d9a00ac7b2d4251d7238846d44e938d323d9262dcf73120a1cd473a8c5b2b720164b1b8f6a98b750947ca4905920a3dcc73a804f017a316c013811b1d2656e47a1d3f505153a4e35580592c2a021c7d7847d11f61b2cac186830d0e3ea47dc84d90a9a119262dcf731d823a9c345802b18b65da4710c10d27a25d7a62dcf73284a3b345bc86a7021a1b2caa19740920b3dcc73a804f017a5d7462d8ec11d7a1d2cbb3976b1d4e1a2c015974108fa23ec36586a50d5224147494c5b9ee639d483b8e2118b61d2c7c34e218bfa17ac106820b20ee504c27380bd0d3608fca4f84510046388436b95109c4317f42f5820d041641dca0984e71ee639d4bae949f009e42543a58f43205612ec7104f439ee6013c73a975d20ee42543a58f42a12b0834105941320ba419c8138735212941de7b98e752eba013cafd95b91ed6587cb029077108e5dbc23e874b2ee2419aafdc0271b51527e7b98e75009e02f439395fb2eba582c013949f18b636a4adcc5fd0be617ac2fc8fad2c6e581402b805300aa41447e38ef11ea656e41b58290aeeb408cb0a8fa898b7009cbae85fd041617ac106941309ce316c8118da98d56517262dc02718b6410c35580591f65316e11f80270416081c106923b0976152c4518ab718b61aac402802304aa58d40248da902ae3c9aa4fce75017a3dcc02795fb2c16009c2fe820b040e17ac2fc820d08a25dd482e90771f5e08fca0980232056139c024923b0976156c79788a318b638740ac949ea0ef58dcb02805700a641dc7e7890d1df15dd605e8f73009e39d4afd960b2eba1c9cbb78f6b2bf602f47b98e75009e582cbba87272eba3d0ebb784510416083411f94130046012484a90371e463d0ca1457738cea1c0a7a1c02711ea23ec44e847d2c6a21940e097551e8542562288027212a23d447d889d08fa5dcc91d963510ca0704baa8f56a12b552cac186a50d52241484a57758e4e5d74ae59770aee7082c106823f2826008c0248f2b24763c8a7a1c20b041a3d0c7ab941324763d3abb8c0272c6a556404381c100ae0154baa8f45121a3b6abb7c0270552587cb1b8843108e014c02a886708fa0c2cb1a82cf03825d547fd8edaac175d743938ec12ece5dac753802b2e8211f447d960aae835d0404381c100aa5db2bb5d76708a2082c106823f0d36504c0118eb5004a) (ReplayFast.packedGroup 6 0x1294af695591ffe1ffc3fe847d0dae1aec44e872111f648eca6a8fe7200e23fc80186870e8e1b2a78fc4d928113bfe7e582d51de93b261ca83ad03713a9e025894c9d2b1ccc7144e9189ba52224d3c20b041a269a744c6b90e3d3a1e167872104cd3a0e0139559014239fe00287fc9cf7011c26d94889cd30f741e58207041a038407280450589399e02180de99db082c106824100f2008a62dc6950072196ea33944a8a97015c0434195892e152a002c23d10161c84133826301de196c0ca80049857171c23b4b79894a1ab4b094b558c5e08aa5a7c0731ff52d3624693dc965f001c0854a5f8d0a1b2a528ca4f1f66409a521cfef20ce538c7e54a3f827e041a51ecff709263faa51dc49f094e40aa51cc893087128765ab80bb172128468198b64941f16bc0c88f588a13122c284494d8416081ca77484bac3e2026a9b830a8a0f0b5ca9d94e288bf502414540bd855a1cfc185408d809e3dcc751811102363b7c0338e74809f02f40278507144e0f741e583d3011a117c161825304a2093c379823f050a546ca51868108a2202421d88a1041608344a68a5f151a3ddc04d83891305202605e804f0a0e289c1e583dd08be0b0c128951b04a608fca51808d0de61a0422882850df23dcc1e9843b11422b241848a8c88bf023405e804f0a0e289c7b9820b07a6083422f823f0d3600fc140825f0046114440483a311422a341818a1c90131144513820b041a2024450894c90130f741e981310a1e3b7c17683a311423db416a8b7888bf02f40278507144e3df47b9804f0a0e023475184b500663dac15496431086202422f884a935300e434a8e692c85212e77f8ede811b141c05e83cb07ba013c425803f058626a40468a271ee60f4c7518f95141e0bcc1a188a11421283e01f8f6b055233b476f811105b22d324d4c0bd009e141c425803f1ee626a43a78a0f14233e3c7518f6b2c0a3e52507c6630a0e02f40278a2727fe22824d4c04f1096141c04b851690d326a443484850936411a4d4d023205e123c815486990d2412a425c20b041a212c4d3c6690cd6008a425cea3041a082c4d3802308a202f40278507144e3dcc1e583d3109602344d48283050210f45078c5b14460aa47d88fa7090a10dc5464a0f9422285a4d4c3dd040e0f4c1778ced206626a450780bb147d212e751820d0416269c011951b017a013c2838a271ee60f741e583d305460b0c1408a3910963f0c51e82ef147640da51cc3dd07a628e47e983dd07a60bbc8408a3b85ae290a425c45107ba0f4c52882ef19da40cc51d84851f8e3bc482895510e6a212c6164a51aa3628f61ee83d314731d3c77f82ed2a19269e05e804f0a0e289c7b983dd0796081c2f983d3047e0904161808d0faa0bbc6769033141e28e452889a7147a316c05d8ec51d9a121424d87c71d723b041be8ed4944f1a64020974491433b247be4869890641c2283ca2720c2013c45082411ce2289c81386891d7a02f428386d70bfa17ac2738f7307ba082c1e5820d05060a041618e6724e6577ca0388f510d2008c228866920861bfc24286ab0e4e560a434d27320260f2c10383d9007a025c795834710d20cac61580b7169d289e2fe85eb009e22841208e7109ce3dcc1ee820b0796081c1ec820d1d46047c14182810586289c2288023007a025c04c8347166a2d5424b8c5b1e462cbc58d8157169d2d568178fb105522d52513ca27205e3ec482584bb00660aa434a944b090239a69eb845a944f17f42f985eb0bf21d2c44f8a272476152c45186ab0fe2587c7d64a27a0463ea435586c7ac3e1a2c363489f8916125c8114507809e22841208e711ee6082c10382830502289c2838ea71d8a3b3475a8eb100721a2c24b954b11ea2274a03845d049a50fc29583251d3600f40c245079ee6013c45082411ce20a0451383cb07ba0b0c2fe85eb09ce39a444f8c5b092e141a44fcf73009e22841208e7107960f7414082c3144e047c44f809716ad39a67d8902f055212ec6924a279d7a409c833906124e6590c35387350d125d2a44fc20b041a289a283c11f055212ec7d88fb7113e141a733cebd055249ca62dce691d692ade0ad9714943305647874a11886e3dda450c8a118b622849e888a11ee6013c73383cb07ba0b0c5088a192c5a288e2fe85f30bd617e475c82a91f59286604b8a22914328447338f87009e3dcc05e8ab71432356c01882a91cf2587c42188471012228473d923b20f939ee34c804108d212d422f8ef1008239b273ccefb05aa3f4a6adcfa105aa3b8a50ccf73156e0f4c1ee82ed14220f2c73382c3143219cc50682a927fe3eaa50ccf871ee62adc08f83d307ba0bb4508804f041608346ad8a18969b025c5a64e7184160834227804100452ade1e983dd05da28447c3804f1ee63ae47558e9702320b5455b8e6daa364ffa55bc09716c928665b280970045284655b83cb07ba399c1618f87009e3dcc05e85fd0bd63a8c50884e71432122c240902e9433047c1038a19012e2cd65c28b3501762d4a50cc20b041a28640114a118416083402080231422286650c82a91ed528461e583d909161224b548fb120e215342a782a9210a3cc41a783311421316e1ee83d318b52ade1e583dd1cce0b0c7c380bd0bfa17ac22786690cee139c37f8727156e3ad475584810d6e569c7624ab787960f7473382c30bfa)) (q (ReplayFast.packedGroup 6 0x3eacaa5940b11c9000e002820b040e082411d824111e2000c6d490510d4e1cd4476954b0d1223d447d889d08fa1174043808b0a56014402a81c11ea606d41b5900f039e53d479348ed9f26082c1069023089e011c01188ed00a2584a4a6c2c124e5203e26e84e3204d000e1208f930416081c1068001004a000c016802b0052253439a88ed101e249c0388023089e5dd479182c12e56039c81d84dd0d0e57dc81348ed8bfa081c2f985eb0bf208347d688ed20452536103820d206e23b47db4927840e083477688ed1dc523c60028f93040e083473f865f804a23c213bc12f27a108ee0028f93040e083411d80570d5a09dc7f58fff124e3ba432f945d11e300b40158fe71f4623b627182c101cd197e02b8007004a53e213bc23b1f2a1ab402b94608477001403e8f93040e08347de8fc71fb2016439a96151f421a6c1608045051e097c073834109ba3f747e586872bed00167c9804f011a001c0288005047601c413b865f11da3ef47558fc71fb2009caf880871f9611f447d9749147523b6027823b00e209dc7c980050cbe23b40378051011a1ab447880271d5a3ae474f8ed51d9a5d6ca3786871d621ea476848f18d5a013c028808d010e1ff4390958511e20b5ca2e8fea91e31ab4046945d20a123b60278051011a3fdc7628fd32102009c478465f809e001c32f88ed1d26412a476c4931d2d09de002804f000e3e4c4a682770cbe3a0c74b904a84ef08ec13b8f930dae013c0378071000a014404688ed147e3ae47e38f53004e021c3fe87212b0a53541678e8920b128fe046804f00a2001411d807100de3e4c36b827711da57ec75148eda0963b147e98f5d004e1adc476808721121ff47438e88929b09dc7c986d7009e08ec0378071000a28fc5a6894d20963f4c7ae88ed1d1242224a6c005047628fc027806f00a2001c0468f0110a611f4455808701162e04013802903823ae474f8e9b129a1aacaaa8ec09e03001411d8277147e2d347c986d7009e01bc0388e891e023f1c7a994d520b13c06027823b00de01c40288007011a3b547828027010e1ff4a268f010e963f2c7ab88ed20d93c067a48803200d2d36027807100a20b3c07c8b4d20963f1c7809584969b013c028808d169a3b147e980270d6e57a25a6c04f00a202345a68f012b0a3ef43a58b8c9e03013c028808d10a611f404380271d452d3675e8fcb004e423cac24a3f969a4184249904284ef3e4c36b804f047601bc038800500a2001c04687270e9e3cbc7ac8277147e0b3c780808d009e0144002823b00e201bc39382771ec23b147558ed50d5656143af87211da223ccac44f61809e01440468027010e1ff4390804f047601c40288f8f2b0a3db27acc04f047601c400a801700fa3e4c340869b05153cbe7c9874f0e4e1ae4782904b1d723f1c7a9904320b2009c252908f29a93c167c98ed5004e3c147498fd31eba23b48444f058926585a76acec51d3e3aac76a849311d928fe11d8f930e9e01f41048a3e84ef412c75c9043004e1294b0b423b800a013c028808d1f2608ec13b904b1fd63bc475c80a11d2e55643fe847d0e42202c47d95511f8e03c416782d920a21af4a86874f1fd646448214e97894a410c24f8f1f204509de0278051011a09dc24986ab2c221aac2498e9729ce3d62662c68908b509de0278051000e02347c98ff71d8a3bec0138e93010e1ff439082771eba01d47e98a3d8d6e242213bcf931fee3bec762804f000e3a4ca2990810dae02340288027010e1ff4a26823b0d36001400b807d0312200c03d90890d7a51c413b82cf0f161c9213bcf93000e3a4c0288027010e1ff4405957c847700140278051011a3e4c11d865f010e1ffca03827720963fac51188e51f5509de046823b1f26001432f8da9009e01f4145827700ea0234028823b1f26001432f80870ffa51343ff9407002a3fdc7d88ec51df63d74b21963b28a6200c81786932102422466290848cbf51cc0278007147a197c780c4931d273a0c24690608cbf412c75c84a5093e410c8118e930cbd3a0e24984872e9240ba73fca3d1fd63fdc7ff86a728b90016027807d00f2001414540499fee127c7f3400587a6013c03983dd00f20bb403b8051011a01f47c9828f000a284478f80491ffe3f9c7de8ee91fee3ab424f95ea8093012473f8f011df63b948aa8eec9cff3d643fe847d0e4223ec51d89172bea420251dcfd31fb2552c7e14a118dae1aec09cc74f0e3d01267c98f1f170204e4508849f14763f0c7a78049122e3c8c429847d10c9284609c8b811d8a3d747e98e79205e028424e8e7e82733bec24f8eec800b01f40278079051e0f4c03983dd05da01dc0288007011a04e47978a11000a3bec2528ef4800b01f47c98e83094a293c2538f571d7a3f2cb54905d004e028416a854f000a3cac3fe88649d073b147ae8fd31cf2418401380a1094639fe00290710ffa01244328f30942301cc03b807900a228447628f5d1df63f4c73c8e829423014403c807700e639fc7828a109cff3bd47ab8ebd1f963d6401380a105aa39fa782c0151f261b5c34d80170d761a04039807700f201443a58f611dca3b6c74b86ad004e021c3fe847d0e4223eca6a86cb1e0e1a1c3af8f049ec301e47ac87fd0e4255447b64f59aab23a8a797c04f00e601e403b80151f263ef47748ff71d5a3d247f786ad004e) (q (ReplayFast.packedGroup 6 0x3ea40438fc305ba3bb2297c65f000600147c983dd040e0f4c10684570a5e1bfc003805100e60bb447884dd14223a44073810d05460b040438c5b1f46356c45148f19fde245c7e546ff8a5e197c00180051f261bfc13bc2771f96015c478427787ba0f4c508827705d923c648686ad11e253e448bcef5022a423c48b48f19f260f741e988f0921b3e4c1ee83d31f7a3fbc02b86ad11e32844a7c82ec8dff14bc34484570cbe000c228800500fa1bfc7de8fef00ae23c4022828a91e33e4c26e820b040e0834748802301ce043411f82a318b63e8a37fc76320661bfc02988a311db045404348a38ffa11f439088fb2b0a28ea37fcee50dfe1fc602b93be8ec701f407593d10dfe043409786a70e6a3f2c02b8a508a5f197c0018451000a01e467680430fe204347b981150a5e4f4476c452f8ffe04342288ced008a1b0c03c8689022a1bfc3b186a70e6a23d447d9587280e11f429788ed01124f4473e47ff80f250923f8c005000611446768045008601e4344865f1f2623c43f88f1b1e263cacaa584dd1e6e24343a78ed900a6316c15187008fe3000c2288ced000a010c022868911e201e432f87f10ffe1ff444e94070e42206c22e889b284a01e42288ced008a1a24476804300fa0f7410383d311460bcc9f08291073a0dac4938fa3049a05745d649278d8639f403c954b1df215949f148a381d61bfcaa582771fdd1fc62288ced0086011434488f10d8601e4043808b00a6074473e890d0ec71bfcaa58f728dff17f42f985eb0bf2503413b90668cbf000c002865f0dfe001c0238043008a1d8c3f88f730e96228c48688a70d12194c478c007041223d447d889d280e11f422e8087011601540e088ed1e165d1cbaa8cea91db23c4a6848a784123ea4791868b206e1a9c36588f511f6501c23e943f0116219480581c12e8e3d3a451c74b000e011c3f88045008611447c988a31f523c8c776868b00a6021c3ff847d280e23ec12686cb06621aa4353903b207e229c81b48a38e96001c3f88045008613c4228807d1f26081c4519445096a04f407282a3124e1ffc23e940711f62394aa595831e261aa434888ec924f021c0298ede91470824451889d100a23d4043808b2b06014c02a81c10d523b6c7838373299523c60ad824c91db3edc7dd8fb9114f1b5c3af869728e11fc6104810d0242045ca428ee88ec71bfc00387f1021a048408b87628fe3001437f8043000e197c00187f1010e022c02b805503823c5c7a2975503a23f3a3f8c0050dfe01140218047001a197c00180b108fa23ec3f888ed00ae229a476c47d11f61ffc44e84511f263ef47e18a3b1e2e1d2c36b86bb0d22560c7ee86a90d2e3f843af8680914f1a2c3ff9407049a23941f7847d11f61ff439082012c622de4ac28733052a0b74b1947f19f523e8c7d086890e961ab436546ff8cbe000c22880051f26082c1068ced0dfe12d427187f1114e23b404387ff0ffa227439088f1288a3ea47e1823f122e008c039892691db082c106805100ae008c11f8fa0914f000c2288ced00fa091c14547f19f26081c106810d0242037c47693d711e11bfe001845119da001403e8f93040e0834367c0e705820a2a32fc00308a2001403e8f93040e0834012802d005600a432f8ced02421d2c11d84e301ce0a8c1608fa10d9e575449382cf169d08ee7d48f230d360b0412f833f051d000e0028f93000608ec37f8025005a00ac3f884e31ef91fc6103820d01ce0b042708fa88dff3e4c103820d0dfe229c51f810d01c23a4406f8b4d05460b0445187f124e528fe45386ff1b5228fa5a6c4b5198a203a51fcf93040e083482184dd1d2204bc0738ef105460b040298fab010e210447248a78dfe048445387ff2ec5229e0908f930bfa081c2f985eb0bf2083444e9407114e3df4a2284b501ce0a8c16088e51b523eb2453c4e11f251bfe7c986d7000e011c0218045147e1bfc25a80d1114e22746629023101e3ea4090874b2c2928fe0228043000e0a8c06788a7280e23947b548a7947e082c10487ff114e021c044811503823e0c35584730aca4f440db8ed903863b6a51fc20d0412016402b80531f8e3bc417581008dff01140218047040e0824072810d0dfe1ffc043808b00b2015c02a81c120463c9c7d58fc71ea61a24aee9747201d1bfe7c99407147e3c8cbba8fa90e4e1a2c12686ff06621a5c81d4a3f913a1a246d48f271f565774348889b201e41543d6904684773e4c103820d1fd6016411d865f010e1ffc23e889d280e23ec47688f101ce5d4ca5748f1896a13742718fef288a3f9a476cf9305460b044728fa28cbf081c106865e847701647c98207041a043411d8025005a03842718fe6847704347c98207041a08ec0708e9101be12d42718fef05460b047f394451f46228c3f8c7f111c908ee08686ab040e01147d188ed008e3f9cba986ab096a53b422d4003800a3e4c001810d04763fac7ff8059147e00944784a3f9ffe081c10680e11d22037c7f786f91d2923c63558f93040e0114ba98fa32bee3fbc26e88ed81ca0a8c478423b821a3e4c2fe85f30bd617e408a8121047623b4a0690671d22001c9e848f191ca513ca3c48ed8d563e4c103873511da203ca4480e5004a011c02282a31f521a2cba748ed8d560164452954a84773e4c1039051208613747488e7b01ca009402290230546) (ReplayFast.packedGroup 6 0x59f2749c0272c693a46200969089df129c2774037806e571a743c05d29f50e2e0e2838a97170fd45c548f18b9e23c2453c3f9114d3a0e032963c9cff01dcbaa4e7d893a540a348c0370d2139e60f196da9cdb01a4a504e2187ee5b226d4c4052cb505e630f81789ab71144a5c480380c6200a386c42329ed1abe39786af05b21b4c38648e3840e238a11bc209046d33b61ff821c89bf1a6c26f446f8d3a11ba675c04d290d316e2119720975b10bc38d827127952e2e309973c970318d42e6864a96f3502427082c296d34dd410f80a327d505de0bb8220969f18340ac83f904212d3613694a496671e3c3cc9738964718cc21587d2963f18642858646962f0fa4181843890d3184c4344a51880a5a92527c26f0511290e51d86810f7a0c6c9d34a3f81a65b8251dc2710e2a4f2a511c0d52e05283e3ca837892c31c5c07445738ae608a24a6c22b2c8a04a2493c62d032208a248bc5a5275d24362139650921318ec21887d291e3178c2f6877f2d4d229e30a821291470f441e286f9059122863c987b2913f188410f4869816e084a40dc42f0e2e1f42407c7912a251d8e218863b01d21f4c38995128e47034c202824f07564edc14883d70122025c1a3816529051c2e21895668de70f0420586f308711bfe20582f7052a10e41e186f386aa0b8226fc0450582097a268c4d109be17fa367c6972eb1197e369870a84fb09f411a45fd80ae5612297c89d280e555a237c04b2b5909de034814503c206ea03cc20b041a01e2134c0652bed08ee00393fe840355c413341f186b209a2024c4d90df50096344849b277d000e0018e75004a08ec7c9804901221d8c027951b0a5e13849ff81f1208e410c24a902283e307c48158489204d07c6241848120b901260128763012207c2012c23b1f260f742f983d30bf20094027808d00da01ac033806905da166402482771fee3fac7a48ff3040215a45c5427784760094027808d07a601ac1ee806705da012403685f30bf201a42cc8f93041239e4100827701262c8a13bcf4505aa3b6a100c869144e1bfc24584a1208d012603685f30bf201a42cc820916c22da459f8093141e2c72012c76304763e4c2f985f90a5e1c8c27082012a3601b4035806700d216644548869041a081c06f82a3291212d47c987230092009436742019f261d8c27087230a5e080404e827708a233b41da828884ef52247c9820d040e037c37982a3096a1c8c13b823b10d2012432f8fb1205e009634a802484031d8ca448f93041a081c06f86f305461c8c13b852f04760144036806b00ce21a410085fd009108ee237823b00da1d8c73647f1813a07cc144423b800639d47c78f930ec608ec3f8804f09c2203c0f8c20b041a2ae40f8480f913e410c24290268fe308ec3b18f8f1f260f2c1ec806b00ce1fc440d8fc720863bc4aa882d50e960464427880f10ce227c185869929ae515427082a31446153c12f82850695206e0338edf1f1e08ec3f8806b00d201443b18f93040e083440d880f0122023408c84e101be03843919027054612d493986890049206e2248f93090a122c8138fcb1eae1a64a2a84e1047a55442a78ebd109a5484795480f81222e1a3f8c3d300d60f7403382ed04123fac7f78ee9091635a466080912dc508ee3b18f9307ba0f4c513852f0476013c035806705da203c3f88f72901f019c76f47f180d622847b682d501222d823b1c0070076013a391c207041a0b0406f46cfa0463f0c42a8eec8cbf081c10680e1096a037c151820b2a361c8c01186cf0d120094939874b12c24f4432f46cfa04e1d2c4b093d10d9d1c8e9e88722804b00e401240499f463f9c01c80488e4709041e982092e620804520894f13ea40cc0768ee88dff3bfc7f745fd8bfa3e4c103820d01be0b0437f45fd8bfa17cc2f585f91fb240dc83390512bc6503237fd03307ba0f4c1778b650cbe1b3c16e883f0e42538c52181191dc91b3e81381191dd9197e93981191dc514be0998e9088df000c73a42dd80721a54a254277840e083406f86f901c108ee0868e91011908061ee83d3288d07c655e802280b7005ca3e40499f26081c10680e101be12d415182c11f461a54012c45b27ae512a002c005163e0564599400582ba056c58b400380fa3e4c002800309c201240128493094a127c527880f2046016c00380451e85016e2288f93040e08346768e9101ce3f0c09782a305821ab47768fa9121200ac39188e4804b000c0028f9309c2012403e8207041a40bc24384992096418422884dd004a33b43674025893a41c4243904b005a0f741e980070086009402d8f3121020d0c77d82f300a6080404281f10ffa3f4c40d86c327c64f84a02856506a654747ae42018382070cbaa8f5c80f308fc0228022804b043408a93d11df5000e7c7800500fa3e4c103820d0006114432f8079004a00b4015802919da203c11d80e705ba253203cc65f000600147c9852f00f2080413b807908a211bc67680471c41080600280030cbe14bc03c8451040233b40238043008a3f9c81b8735114e043408a93d11dd9080600280030cbe14bc03c8f9304160834100941305ba49cc8338fef1f961a2c3f842019fce3f0c3b180571fce3bb408a8201010d0b7634c891c84033f9c81988a280f33e4c40780b10402081c106800700a201e403980e7291223c4160810d2e92))))) (q (q (q (ReplayFast.packedGroup 6 0x4341aa8e530f763fac217900327a24ea43ca85f30fa54f4660b92849fd742549e8831708561e54a5a87d306ee17cc35e8feaa7a30d549e88c178fc6305a9e8c10d06aa3d3c81d5095821a3df47b04faba8ea1dd27abc10d1eea3dcc7ab8c7907da42527abc297085e1c5c7ab8a3b05e61be437b86f1276e3eac007948a924318ec218892098972ec41c38c4aa73718ec0748909046a4e3c3838785031203ac9cd500f8c76403a9dac8692e3634a29d3d5071ed9390e7218c7687730ee421c53958dde1b820b9c77f02e60d329c4c6b90f4948ee3c287070f9148e63be82570699467637c82c68ec703a43878762a10b42146bf5159906a3c6a721c3eb1bd6390c2059155aac621a2838c29501da0b8281dc10d20753ffe1f5886886ab0eb41aa4fb180ce01bc0fb41eb83d608d21aacf230fba0d52521c7791d2d0d561aa8a431ca6100c103810d0f7610bc38b881b277a2bac7dd87910eb21d4cb9c85149deb137428a4a4386aa1f7474887dd14860d5477a8fa120e2209c9c38e530e2e5be46ed86250c6e334c7d882289deb25847294e91ad86394a521c7e314863942588c2451f5d290e1aa87dd052e10045888437049e290c1628fff0df22de477a8e331c8a455494c4b1186aa1f7414b8401049e0b1437186f90de21bdc5bc800314864a1c7ff8b0f162238cc7228e9122ab11643bf8e5c9fff04347ff4a43852e100412782c50dc6000c37b86f1085a25845878b111485425645388690162391437c95cea11f178cb56508982d65ac2836c7dd1b250d561aa903685c308149c3885f05c222127b6c62f1ed940de3ee8e529fef0684a6146ff87da209c41487f710be224c37f4fa98fc63fdc6c84a0f81ba3ea24e6c7e31b210d56791810d139a0d5481b842b062e068c5074355939a0d540869037820e3d747ca919a86ab3e2c4e68f9520da1c1c086863b086240dc6ed83551afd42063c2890886ab0fb48388d2f18da209c41482950406217c442889305c60d5421c49cd939a04340838f5d233a10dc8cd49cda0da04344e6506da96a03a47ae906d1bb603a47c5908921021f3c312908f1afd1fd63fa8838a11f0fb484a8839107621846698205211d42561158cd2a10342240748f8b11224e1c84a9081192d425644893870f9e334c31b9084a11303a48448d7f0f260fb46698205210a20e441d8861211f1bfc697508981d23e2c44893870f26422464b8f651b1542263c98891270e03a466990859e36392a840c22b0c4a1f3a83eccf31dda30e283bc19b2d3541c66978eed18d941b608687530eb21be428a5067849e0a22830c107233541762e1851d2975416620c822aa0ab082c18c93a69fbb03fc7ee505184b205bc1a6504b82ea5c72823c28900d60a4278dc0ed08323c6a821c0b51dda40feb80885b105940ee0838f5d233940de81796e0a06730e44348d789efb03a44e6c4310c76403c7be49cb81d21c3c4e689cb0ec540be9c780a31eb13df6389870f080210c431d8209271e3d647be80a308021bdc12d82caa05718ec9ca50278c4617fa811cfa71069404e1f1900fa71e402e0548f5886bf0a541af8eeca00f05940ba80229fff1c5c7ff50038e2e25847ffc2971f065a74a4293b69ff710342078c969fef03b46714921924201c491c4ff385fa0c246c84fef8cc654927f5c4010f760c5c21583e305361c7a7f3c9090f2a3d3a7f0c7e31f793e8e1eb83c907ba3e8a7eec0fd00453f660b080229fa708d49da81ba9f9f2fac6f2819119513f2e18d876a945f28ac51786809f8f09b41bb4fc39a120e1c5e44c179bd60e1c60b4fbd96162c343404fbb86361de4a164fb98c2218546324fb7849e0d327d9c79328553ec60cb8e4a9f5f0c640114fad8efa1ec27d5c401274e4ef418d868086bf4f6c41342e185c20d7c1124fa98c4208827d3c8291dd9238e2018621277a4ec4340831b0eca0f8c7d385fe82f31884201817911c64dd411b870502ca008a7d3c4ad095e0a827d1d3bd2b620f8a7d0c40f081632a27cac2fd060633ca7c5c40d0816355a7c3c11d227d3e0e21793e69efb1eec31d8431271e3d649de801d01521a0418d83e29edb03b41154f65832e0892477c8ef069d3d86083919b1ebb35fc0768cd29eb308d49c7806f02093d5e200842f0e2e0a5c9e5827f05893d4e9c4843888db011c2364f4f8c7610c44848235271e1e4c037956e9e9300640dd4f458eca1a027a1c0670e153cde05482a09e630c241818d409e5f242474480e89e5718ec21887d69e4f1c6c3404f238fc639425b4c61f16d13b663758ed89e3718b41154f17881e08aa789c40501ba0b22785c0ed1e0f063c1124f058e2e1d4a780c40d0816364c9d48dec9dff100c0bc4efb832e3be631682288abf05cc2af4ef58dc62c4458782fd0606000c6c98d430de21bdc7484ef184ae0a42776c6152e353ba675e87529dcb0bf41818d931a86093c14b93809dc71a0476d827b06ed23be1eb82ca8edf1dbc4774edb8f1e1e643404e919d220f3c5214ed981720ad242ec88f10b93b5620193749da3093c1484ecd852e0b1275ec7110e2a1a02134c48b04d1142608c850894bf1ab452f4eb98d56579a758c4972aa53aae242949c8e0b002438249178c4e245a74fc6872ea12d7617e8b5c956f0fcc55b4e9b8a3a5bf2113c62d044d219601488649d2f100cb494e9587e2) (ReplayFast.packedGroup 6 0x118435155b9ab72232aae3c15d2ddd57163bd87771e4d0d9620b83650f0a1e1c83e8e0eab4f1854ad355b9ae6a10e2ad8c77b0f7108ae14a822b104d56b61f8860f02ba084268fcd1f1dd9569e74a8eed17913bee20a8efaab17066c191433387e60ccc77642b3816a3bb43e082b28667055c415886f066556260cb862d06ce5a8c11455858dd24ee2ac1c3132a130a541fb8eed08265422a7cc1231b6d4e9e0918c431a9a32746808dc52a224e9aa76d3d5066d51fe0918dc50fb2370aa27c77b0d014ee630a83f9289e229a9c1cd13016a315a7e1ccb917ea063c6e64f278e323c9a60bc00702fd2d56008800701c50e4600e800f01bd06be20e8b5482470eac7e1812307220c5c60b81af021a09b4144828f04aa0272942cf231c010e467e183911a5e51fc9c1947f250a0c0c70053839bb638041c38c069f8751fca764c17982e0e547e18c17024609b418b8b4d021a0a24147825528913f0ea769655182d347e9dc8b16982f0eac9c18d1f182e3bd66e687e31bd5305e9c18d1f1dea4e0c68f95850246560c2178c17030e063c91282f50371305e60b8e009deb32e43f18ce29a3f56149c195831a3e100c0918717021a5be42f1821f0ea63bd43ac4d1f9bb60e4468f8fc3197253e45de4fc382461c5c20a8fc32adf1054b7c86372add3f0e41a9387105222447768bb118ae0e1c58b4d1f821a3f0c5e48c8b1a3e063c864922529965122ac2d4ed2707048cac1842f2705560e6ed83912b0651fcac29536ab0f4fc49ba55859efa3e5470b94f9860653e2a3fc12307f651faac1d4ed2782048c21094ecaafb0a74065958caae3102c21c556f9df6392a68fcd1f17913cc67988d13060e3852ab3c193031e33720d7c1af2d712c3e55387dd161d5566121824105dd555e0819730aaa7019ca42551d8d361bf2a8dc27105e154163c387c89dc70c5c3be87791dc5529e3df9504a5f306bc0d58022a52b010c022834ca097001c08241238756048a054c0a92c193d0e7a1809ca02714942ff4fc39f86344a780c837139720940ed48e388523c02091c9cb02463c8a1aac42b2dad048e22189cb06aa554c3dd83911ade048c2018207021a529c31d843101d2242438787132026248494a862111c6095c1468f4320960272809c20708061eec218831720254a5608685151bb6301c71b8387252a4be2a53c443072235bca37c10d1ec14a5627b8e269f2b1f747004d6f9f2a35bc6b150438fba33927becf7d17e93ea631685a928dd3d7630886e70f850f0e41d83c29d2f3a5c1e793c09beb0a24148806b27e5364617c82952961223e01e817e898f223c2634d6f85fa0be46894c5f81ca4532091cc6d139635fc1c88f950246547482187c12529312e1c384389397110c70046ff80de06d2115c0ed0455048e221812318ae1bfc3f18c768dff048c086844318ae0d545d886ff18be3d743be877f139631cc2da8c4b05ea041c2e991a49897272c2158c4b20751bfe62b87dd18f1048e221876d07220434a76955302463644a8d92850dfe466c6a080b5227e529c021803b23ba431c0e781869a83344c3f18d408dff03ac076926f1f5232e2091c44329da554c6b7951d052a0be405a8f5d04063bb4091882710be37d420686ff05ca376c38394b49beb37d45fa4f5d81d649bc7ae4d6fa9da0e446b18a4714962f5c6798f95016a35bc041877d0ec63d740915553888654ee81b8e00a0db41b46b155379a2654963ee8d42aa43140c0954d1f8106347aa58c3f71c4252c476c53f58826106c6f6422b88324e1c42f822b05ca18949fa551d872234baa19d4330111546e18082f91a8141f62e487b69b2330e46798d9120fa18541fc86e9289f20c4a275513816a048a9d3d3a71dd9544620c841b19c95426101882eaa071c4c3e853958e1e4e52159c82d10b60acaa7dc1ff03ea17240df50478192411c01154f9870e4a12a7ac51b0ae718b42b941dfacb2077aa61c60f298553be20a894ca9db0d5470054d18c1e0faca61c159042152e6033806b05d9528e0769060a94310041a282c10441527e33886770e395276007802102fd10fe211843ea90f17bc06480aea8fb0fe44345475820e463a1c8c3912cc23802a39c3f927493f2e291878d0ef23f2aa37c51b0ae5519e9c38224a8c317242ce545d890a440a7a1c0691e85514e27e84c6a89f24bc3e15447846a01bc9c75445880205d406c8218a88749ec8cd82df252550ae03481b4a81b0f5c161537780760272091c8a726ee048a0ebc3f903ae4e92a05c875104d4fee18b879506ed4fd638387d49beb020c6fa53e380d206ea9eec425087d208e4628822a02718ec80953db88420e8a9ebd16f21ce043c8d953d185220a249d7c06b292d4ea6035958aa12b1e5448450038b6a077a7f5c0d905853d5e2d493ae9e031e6c0d983789dcb063c1b34391849e0e442008355021a0eac833829100d6027406c803d276e0f5c1a34a398c5e50e21c8ca390612394451c8f571dca093c1c8826d05113b9618b82fd0802043461c824f07220fb430a8349068e1db40a993a5106224bc3e186e30fba10dc7808ee49eaf1f747ab810d2006394a7bec7dd18313d5e51c82fd06aa2f5c6ab83870fba364c1d5810d1e033df481d41b1836208ca51cc7dd1e463fac1c0810d212a400c7ab8f751ee620a41f68f011471425684a8e529fd7)) (q (ReplayFast.packedGroup 6 0x3fcc6f54f8b821a3d3a77ac253058d3a263b183b504a637d26f5cf8b14963bd26d9c4ad1d11292e1c195b8923f1cc494742b5856a31b233dc25305110ad638582b51afe147e17e946e856b1c2c45180a50246147c6db82090f7610c49de83eb0cf640cc41488931496043407489090d7242543c58f8b056a3fccb5b93a48cf7043484a8f4f0cf603a448486b9024604341da93a51bea0aec6d9467b85fa1f8c6f5451fa9f21c2ca84820911461eec21893bd29da029428f8d5706260e0c7ca8d851496247c37c876304a61decae7451f91460294385950929da043409182090f7610c417e890901d21ae428f86f90e1e403c33d4e5b876a0a3a28fcf8b07d63bd4a8888911126217c43a88292b5a147c3f18e5aaa6f0b0c36b869b0df542161f890852b5954d600d8015020154c600c801302092c5e3c98b16aa270ed481d4fc39972373420a8fc317ea0894a838e948e1753b4700451f8c3a104c31d843104121eec07489090e0e1e1446581890e1603ac172829307c6147cb998e88aa230e0c21c4db392121e2c21887bb041218ec1f18db30645542684a88a2aa0b0e141b354ed91460294a3fc3fd2a614f569ea8e94a7eb3a549e1c413062620ba33dd3bd07c60b1433d876704a61a02451c8a31ca5075e1c1840f0c2a0fc40ab818f1d2a075c4138829270e224c112811508713e561f895ad27aa571a451c8a31f294ed618f8376866b0c4c19a53a58a2a1d6a9c2c26d084e4f2a9c1c5270ed50b363db82cd0f713cc62ad855d0ef611a270ac7bd06420f8a33dc67b00420c8a6d9c14b0469228e451968f01492aae31595049147394c3ee8e531e6202940918aab1886369464e8d4d07f20ff420c8f6d28fe20d4220882910d2229c6d980b111452aae79880a51afe0434a888aab2926315c65c8dcd04060fc430a80ed1eda1f6418988351c2a20a43f488692b5a229c9d28e951bf63824058815317ea1be42e783b503fe0b1c140810723320b448cd4aabaa2204341cf915518ae2aac5538cb907e218547b68835105221a445393a52b5a3a546fd80b102a638245fa85cf03fe49ec0fc8093033a041ca41958ea2ab0e7c1fe95b69c870bf48aa4deb9bd60e0c7214c7382b631ca93dc25101320a42798cf312a7548ee1298782a2d317241e0c79b0f6d0b8e1e0831105c542160ae94eca0e306040ac91dea0db041411c4f7d80760382798cd350149399e21193c29a6b108c5174b178b825372517c3fd0881273620584111bd9272e0c881da8cbf0a24af5828e86cb18b4730433b878e0de215ac439070642546ab42b3883a18bc210826d072e0acc41d8933087a0f1c1e4837724760bba052c0a518d90ace1cb841d0c5e06bc11480eb03120ac6159890c8457107c3ca9384814b34bc05281231dda209c414938711260cec79182b104563e8458b82b506ca1c5cab78dda86cb0c0c776882707f2048c1b28d4d20e2366a1b2ceed1052224c58b8303105a216c05a83f913990ad664e8383195108ae052833b05623c8c39383f91dda0c0c3ee882d10b602d41a9842b04560b3c38b826d25260bbc93d82930d620ad432f953504c908ae21583031dda20a4449882d10b6209c9c380b507f23fec58b943b045642141938c97052a579a158c3f91dda20a444983030fba10d4416885b016a048c6e28ce5081e2c5c1c08383064e37b4af382b1052a41b219dd4931c010ccea49844485670f5c5a642a5939620aa052d493014a31b40918db707f20acc1528365016a3bb4416885b067625846b783331f16273619383832bce0a546ab433b85660cec15243659a120e0c689433b9c021f74173c3831bd90a9615983f90c2a080c091840704120a943dd843112c203a44848d6f0e261c3c3c582e7067634246898a2f0626102c21c88911126221441482932b5a4ed41f18d350c3a0c8c2e7877b08c214842ac433b9dda20a444983331f162c5a199cdcd2b06358a152c2b3054a0ed41fc81232a6e3bb4413882b105221d443788930666385c6e683132b8e0d9470482610b9e0ce6144828f0f720264b8343338fba27346f642a5ab4e20ac437882d10b654dc7be80b502ae0cec18183391c2e3734af1841706660a94af3433b821a048ca9b80b51efa055c79895a71052224c203916920da10b47ba91dd227e0cec733516987f24fd414a84392bce0c4c6e64f31a282477c021957a9a830c745a642b3a12a54ea052d49318da048c2039513014a0ed4af640a5814a0aca28fc5210a3e0c8a159c1231b4a1f8c6e140a5aa2657c409184070412111421880e9014a3cc477a83831a264e0c70a82b32b0902963dd93bd1e62029448f8ef51a820c4c1fc810d016a3bb48b4882b10520e4443788932b8e273470485cf2b8a1ee24e6c40b162d247e4e68d62814b3cc46a082cf016a3bb414a9169105a029442d83e3123e0c44a848deaabe3048c20395ed888a0b9e10487bb086218ec93780e905ea08d4a2381bb02960f8c054c2e70151544e84a844488770bbc1e4843a856309b4776882d10b602d41fb8289051e091c03e82b12a260a4c075890cabd700fcb8342e386ee0984171432787820c9c15855e787ee080c4178eec85670cb4159433987ee0ce49dc55e387820fdc3e08328abbb1db43d8546b8eee51aaaeac15703ad4e9e3c287b68457048c6a68d01274e32741158eecab9f) (q (ReplayFast.packedGroup 6 0x3b0c760974788ce11a42aa97458d3a4e32ba1c5110a1603945c38115228a58b489244718a22142c07294e108e24512ba0c39f2c7111c628585110e9e0394393914b09261aac02c914d0d0a11c213ec36b04f95cfe7a48f58ae7b1a2424294aeae6b0ffc10c55978d7a0a2a2b0c61d2b2e1582100c6ad04010b6e20783e7062610e416d8890ae67056415294c2a78310c49e05731884a1f4ab97c635084608d2b95c18f28720e14780484185562102b8ec2ab1a615c561ec83d306e916462c88c668cb319643ba570780ce0272aa4c0272a9151de35b9476adfb1f6470256ef886208d2b71c7dd1ca95b6e30c96c6adaf17d42f38558ad9318c4b4656b98c3a156260bc013182d5ab62f6864aad4f186c110538d8c2e16fc9c65507a8e6541c11456a59d2a541c4935655885e1f429fdd655093e124c97d4e97872a4fea1d2c3a51d2d419e1d590668a13017c2844343ac5a0d0a382c2070e093d9620a8f649a830e746a0443f87fe10fa83bc16320ed3ee63038fb89703185c5c054e787e25cba9c1c32127054bc61ee80030dc60f2c16452e9805649ca8e3c06529cd246e037891a8cab1a9c32a481f80ca207a70ac20b1c2946b687c8497223131ee63d91ad238e0b5c8d94c7ba5e231ec9744173875a05ca18cc011000e039a0b0c16106314f5e2078926a0b303b482c5309808e11a28ded1bd261142769eb909d214e046c895446d89c611b2af8d5f1237a04848535655a5fe121c98246a38efa096c35151bdabe246f2b28d65121f2595488c56a380ee08cab49d0e921c61214872509d8222045484e56918032002c071567d897e451ab3cc14902fd596611f9658acef127c9985007a00e4dd2b2dc3eb04255946b28933b090e4d42b2cc243058959562429104aca3124c24f9326ac7b5804274563580b23aaa94ad29529310c662928318ac67502423294370d3a0d327c3cf8708cd58c6b188bf10b5a381ab18c5b30b4a2fca477c04d11dd3e1e2018175008e086208fc11f1f0d58963339772aacb08fcab24c1d816e3072ae6c469001a1a024a0c941128e28dc17c8a12928357344a082f71279573618182fd14190346068802286330c64ae656158cc65cfab09d7370e055846795843108fe08d27ecc0431fb158369a2935d0926443ab05c4012ced57b634c846488db1a64236479f879e0f141a7411d88561e7c9da4113823a044c8a3810f219d044e08981172135468e4198228823b468c892811d213d308605c80b5184107c603081f091df1004023804b11dd2cfe59f95ec823f047c8a3811b219d047e08f812121353e1e9458f87218d58163378528abf70c64afd56038d360d32afdc16102a157de17c8d60abeb100c1038fafa77a3ebc1f1528185b20b5494055f1822a046488755ed98fe323c17c8b42a5e30b6416a92f098f70b7c98a489f81aa227a59fcb3f18f60bf459e4b3f85ee0c0c59f52e3a2de0abc97155eb814600ec07155e78c4e15ba7a4c0111e91578e30f8da8ab9f56b4a838efaab8f004c003818485b7106410282daa89f1ddca2755b9813604f2adbc411081e3392ad3c3c50fa5569610495850471563e2e793e903fd0b6e9c38875110a089416d8362ab1305b4110427584ea0a3a7e7c1871f9d30e620a8c389d37187c74d484181122104a25405baa6a016c340553f873e09b4a9f890ca50b01bc0db40a5814a4a12ac2c37107c50cce3e09230814b0294b338332a4730eac91c4feb84a23faaac1c0192add55ee06c8169043155be218909505ea06eaa9dd5312a210dc61b8953aaacf1cec8894a4b8816292a825c0092095556600480070205555e31b87d49e8b4ec47a285fe80b7016c00e8100aa77052ca8855139b7e2f942d48dc0aa231d9c1915509862653e620a9588a9db0ed40fe4c258406081461246978d2e1e0a819c62102d240ca6a0c19d1a8153760d4806703f9283e2028a0e82ef187c20280d902ed2aae20b8aaaa8df03b44a64f6d88363db2639c15718e5514631c94dca74b0c4c842503b87ce0cda7c1c76d0b463e0a819c0db0435403e1e4822096170c745854661847a19841324fc389be0a427c5d67916993e0e3c287ae9ec31e343cb96b69e9f2d549bb4f2385a20d8a789c6bf28a13b9622c8534825713dc0954e8982b65c3261cc83710f230e26f5c29507de1fa26e1c6f91e2530e618983851dc92d361f987c2961b198c34d8df496170e7c5a648a3870a0cda28fd3c72a89075e1ff95a4830f559c60340a583ae029445194ed030e147a537c3831ea51c2e00d80152aad147e70087e30a3e206c728451f885e2eb414b810d0f163c8c38b969d1f06040c782801d2ab25ada15ac2530585061e09180a5114653b40eb896101d2242438587e31b8631dc5858b0d0e3218ec217880f04a649bc11a82eb03120a241458381076a01f4aea818683af53b40eb8c57056a147c61c41d7824636dc45194ed056a075c385946f086e544a0ebc10d14de37ac7b082fd192e355c0eb8bd69bd729bc0868f61086e0e7c81d4a6f9ac62fd465c86151d2a03b47e1882728764e1c78d8e0e856b228c31d80a5056a0f14a768123021a1f4c3ea86b91bd629bc5358da5212a1f8c6e18e891e9d37ae15a83c5114618ec3ea87d30d720294a76810d1bd63d6400d801d212a3a247c54deb8c760f143e9823503121e141f290951c02) (ReplayFast.packedGroup 6 0x98c1be908b06ee3134a024473813e220439082811faa3fe4a2687bb00ca3a0ca7e947729c60b3c1a9880b0aca160c8414263813e2204390828520320a047ea8ff904ce3d7c3de87bb08e63bf416a805d1d0e098ca4086a506a62454845447385020a1404f8ff91a161144440872120323f541338f5f007e1efc1ef85fb07c217c41ea85e9047e11cc177908320121ac416b82650a5a0d6c789908a8a5b420c81890731ff217a42fb869b0d3e41fc84385590a5a1cbc3aa8d8688e711fc89442678f7e1eec03095db06b2538c35282630da6420a04fc881289a1c8414282810f7e0f543dd83db1d6a027c1ba84730d5a554434882670f7a17c43dd85f71e9a3b7403386b31ed23b147aa859900ca1e94a7186b91ec53b1635f94aa8d673d6c2f885f70f0a0d6c359859b04ca3d5416b956b1ec51a46aa886ad0d223d3476e8ec51ed20d6ca7e82651eaa0b5cb168f629d8b1eec1be8f5500ca3a0ca3b94e3059e15942c18f628d231ab43df87bb04cf0184aed94d504ce538c80e9021059e3ab2239c2811edd027e140828511023ad4bb088f5113a027c35286ad0d22220a04fc281050a220475a87210f7a1eec762809f2aba0d4c40584730d7e24562ca87a488e7513439094e32aba0d4c13382cf0f7a1eec23987a50d7251ec82944738f7e1eec2b284732281202e1428f7911021c84a408f9e813f3b141408881289a027ca3c8fc8813f0a041428fc11d8a220475a976111f2236c47a889d101600fc1ea83db047e11fc1bb86910cc6027c78c89151f8a167c29596490aca161c7e881d30b71245648a95d91fa1027e35d8fdb08a201a413b81e127e25cb4111809f013a04340798ee705b203ba348c3db07aa0a04142847f06ee114401f87bf0f7a17a42fb823f1aa21a047e2869f04ae3f7c3488f1904ee07840a285872b453b16762847f227945067569052a27b0a047c280651edd44c680880651f81406e7e6806520893b1614082851d8a406c7b75129850a576422887bf0f7a08fc35d96c50d01406e7bc835b1f3d40260348131020e0274b9096489d8f1aec3924ec585020a141ed83d506ee374275ac3d507b63efc7f28eb506ee40241ad8dd09d6b1c847f294eb1e965134a3d847f1fd922061428281047e23cc75a8ff91f7e3f94356926b200a3b1480488810f4e3fd2440c6ad24d640143df88811fd2194ca7488ff1ffa1ae451390010e663fc2762c6ad24d6401432986cd29d21a247fe8fe91aa2535c5138ff51fe21acc761c7331fda1aec8004eb591e65d847c84ead8d721c926a8c7bf0f7a08fc22786a10d011b4e16787248cc30b5c3698660989b3f541ad83df07aa1aec6264d0b88a23f5480c87bf07be17ec3de83e10be20f542f483db047e1a84789868121160ddc35d835b189b0bbc84182d71aa1220e35586ad1f9116f63298727021116ee80d8a27202911c683a8a2720bd0e367b78f752aa23b82100c6890d0e40f20f6cec508e2144428580e52136144428580e5227e1d3c393863d2af216ec10080671d5a3ad41c6918122ce45f43448ec303d90e3634280e51d6a019c756863d1d8e44f40f6c06701ca1ab436588f511e623e444e888311b60e342de917722fe00dc898803d03da02722ded44d0d5a019ca8c8009013a079c8a4955522650e3603380e508864514a8c8009013a07048a491410b7a10dc1c68d0b1bde59c46264ec78d0a039475a8ec7228a3b0e03386ab0d9623cca8c80091d853b1e03380e51d8e454c01f8ec38ba2027275ac0671d5a3ad47619163090a4582761cec3225245128abd5e5226f00fc144512d8d0a23f2894c6ad0d0a121447e9128a2570aaca2551298d5a019c74182cf020a002404e95e503e644dcaed91749d873b0c242848f22f13b0e8bb849b22fd3ab6a04804108d2119c756809d0d3a185c14481ed2d5a157275ad181090a123c8be8ead230908062dd95790a22142c072913f0e9e1c9c1008ec3225201042348eb50d0646048b386ab224d44a68a2848522853ad634295791d6a458c35691269d6b1aac242848f22863ad48b2912791fa5542761d129090a123c893912b1d6b01042e584668403144428580e50e4e3ad43458ec704023b0c8964ec79d86459a75ac50b0e4e3ad48b3912d22ba0804a04868922f93ad639386851d6a458c894820180ba080275ad1250d0a1c9c02f913d04030b5410045bbaaf2144428580e5227e1d3c39385bb05023ad4763913b0d56039434586cb11e6513468c82ab225a44d602f955a9d8f0a048c091571d870aac68c4eb59d6a168c247849b1d8645da75ad145090a3ad48bc8ec3808211a434e82830f713b06155915a9d6b3ad402091429d6b01ac04e85cd08ce450a756c041013a173423345bb80d658e417581072cfe55a2238c5110a1603943a7872708e23ad48b8915f22e616ec249849f094e45b48b5916f0d76509423b85bf000e119a2ddcead1d5e18f452f88f911b63b0c8b686bb284a11dc00880770aca50c489a8ec122de072c2dd4ec3aa82297a75ac4710a22142c072874f0e4e3ad402c8ec31d8a2e1c8a6913d0d0a080417c8d189d8b142c28880e522953b0e249914a9d6b144428580e52e86451435d942508ee0044003863128623ad47638ec51d82460c24e974722f53b0632295fc9d6b127c2538ec10c8a16fc2338eb71d6a57f2760c63122f2)))) (q (q (ReplayFast.packedGroup 6 0x55240458ecf09be423452f88f3289a51dc0c98f6300de11c2239c05729c655447818d510f0a53543628f6300e611c476795cb2a9111c602b84df01464234a098a5f028a23ec79c847d0052021a133c43d1f2255446a885fd059e1ab402b955d06ea1ae423884732a9214b4133845b1d3e16842dd84df23223afa2ddd19120c9168635087bf0682093c8488ed309c61c0a133cf9106ea1ab402b955d2aa210f46a886b908e217f416784730a5a5354aa483530f7623cca2694770aca04241d583750b76099c2d08e988b7716847504267813e17c41ea806f2a72542c133810d205e047a133c08704ce168626f875a8a5b015caa483531e1241bc76b874b0242021c045802903823cf419f84df25ba297c479944d28ee15940c98f6900de505a239c7bb08fa23ec2de44719aa21ae435d95511de6416c82294d50e9604847aa95cb00de015caa480871d7600a4051963f1e5110f67c8805729c610f447d847d2a9211c42fe82cf06ea0f7c1e687bb02121d3cb1582c9075633aa238c6a1123a3b3a21ec05729c635440268f9108b610f435c9749211910f622d805729c6354423886bb087911c678f908c88b71cfc52f443d9aa217f416787bb0b7a1b121c6c33f19d50df63df83df07aa1eec35d962d05da1c921bbd62b2e920b221bac09f051d0d760a281e503750c3e452926a84cf009c0148e9c84cb127c3664263897e116a12fd049205a41e435d8d5082871a14394409f85020a1404f8f9104c6050cb2f825f07b60f541ba803f07be1ef42f887bb0bee220c2cc852d0f4a1a8423486b905de09941338fed1f923d54829904906b21cd416b84a11ab23554822850b0b56355a133c48f09163f447fa907908e20c3c39a912c84cb405c247901084bf0df412f8d512c02535c2a7826520223f242dd8f5484cb0df412f854f29ae122c13383cd07b60d2c35c888307aa173c21e826511e61c841ae8fe51f82407489894e286bb0c3c7df8f471e323f7c0e2832f086e2f7a187c06511ce3d2ca718f6284cb0d6c13286c884bf220c12f84851ea23f148068fe929d61c8447987a704020d6a12fc88306b9050e1318f91013e0a14140837711060c3c0a1825f06bb40447f68fc91eaa4094a75868908e50d6e3a486c884bf12147bf41438be217dc2d0803f079a0f6c350960108d2535c295854f0696097c507814320423f8c7b48f3d071642620a1c3cd07b60d2c44183d506ea0d6c7e08f4d20223c8480f83610ada050c40f8d9902ae31221adc88306b63d1c7e48f191fbe0d742b6832f1b310d6e1ad838d1ece3c347aa8687065e1d7448994fc871b53ac42888e1071a15b42ddd05707163ca21c6c35b298a36643c487711e750c3e441852d061e4124b0090111f923d5482d856b298a3ca42ab87b486ef098c2f885f706ee166cac8437784c63e4404f828505020ddc7c48f751ef23e7c7a08f6f092e1d2c35494eb1efe1c84a6b88f31f361a1c364437780da11441318f91050200fc1ef85fb0be20f541ed85f7047e509417783772a56054411a8023020e02bcb158f751f3e0e347cb8f7f0d521c8439a8689117d0dde036845107b60a14131803f07be17ec1e685e90bee08fc04d81310266087c057802302a256442e08181068a1ec2132c7312001098e13184790b76027c131847f08a23e4414282810f7e1ef411f87b50d3e1a0435286bb0caa0ddc24d8ff520f21cd4132437787be0f5417783db06ee41047e2900d1fd240e41ad873505ae356232ac72704ca126c7bf42659fa23fd480b907b20f240b41ad82d70d1223f413245bb85020a14131847f1f22354435286bb0b763f447fa901720f641e41ad873505ae09944278721120e23cc32a45bb87be0a041318d510d76027c01f86a108d2167c142847f1f220f342508691144e247416485ba8d230f7c1ea82ef07b60ddc8378ff11f9a4054834835b0e6a0b5c6ac95bb0b77507412f426385020a1404f8f9104c61a446a885f10bee16ec3cb85968b7700fc13186912c0257942c4854f0b751a467bf84851f09098e01f83d507b6098c1bb82770d2207a4af281b90b761acc369848b092e4092369d045090a40a2359c5f107aa04c49c745bb910600fc1ef83cd07b61a84b00846929ae14ac1a5825f2d02035c16486e3144e1acc245906f04ce16ec80d8fcd1e5a41ac1ad875d2aba0cbc48946b3879a0f6c1a583d506ee40447f68fc920b63ca482b904506b60cbc3a58d9c8d23220c2968f85061f123c2458fd11fea405c83d847100ca5204342873f11f9098e131852d061e3542296c52d090a123c816452da092126c812430f807e0f7c1e685e90bee198c1879049093612843cc9025208a09dcb008a27123a1574164877f04bd0c3e2478f8c84c700fc1ef83d52bca0c3c8088fed1f9214b435c82ef20a60b5c7f69011079a0f541ed87a70f3210f482b8277086e3ca41a582628a5b04346a89025092e41143a484370262218c779430f91061ef43dd848509160c3c6a887a51fd23f141a987a729fa099c239c7210e9222fa187c7990d72198c01f95e5021a0f7c1e683db04ee1e9c1a5825f0546099c1878fe91fe2289c48e82c8861f220c3a486c911ee219c18784371f824074898850684cf1a14343820120d6289c8484263865e351a04fc28505020f541ed88810e42027c80c8fd51ff2099c7af8473209a) (q (ReplayFast.packedGroup 6 0x351e20a819729e9342e21296e499d7124c87b4cc5ab6a19020efd4c302b2077a626c63b189355bcb774b6d8fca28ca480c42f12012b5e5b68e7494bf10c417a4a33a9262a5a510c021002e007431d8961086255bc8364a0f82b65caa4dcc64111aa539a419c8330c8126a620c96a493130fec21296d8922b0e3c2fd4913883251ba2afc77f0b9e157a29cd5ad2d3214e2487c45923c1242e3b991ec920f063c8e549018e2e0bca47bc62101aa0882441c3fb1105239e2189720917f1884b7a48ad890e434a452c4311eb1220e18b838f0695220621196d890c70eac7db484995ae05644c4484188563a5a40fc017001e52240274811840e186c255480b816e2702402c7dd1599200e3c187b88f331e6456e86eb14651e6637386e914411e261ad922c88e311c498147758c6216623b8c65d157903c6050890b102203c23b7c3b501391ca621b92888da74a6421b92868cbb1974228872909061b4a394c451089e4aac24792a48dcb18d436ac61b0c951b4e24d92b88d670bac082469f885a5c82348ca9108b22a7a347c5e326e9197632e844f25961214954465d88a24ada32dc2a9230916f624885bc8cab18dc2ff46538906123c87d45fb87f64f722dec49d254916ee0c891ca8b4310b49c744e58c3213922b4c2071371159e228844f0ace4a9424592aa8acf120424b92b88aaf127ca2e45518a6251f22a6c42d046914c605b96728a5b054ca3945079056231c29b44ef897a4ab2263cea5276112ae3dd8633276111ce347884088e34c5c2b69240821f1a1c39f82ad0d9223d4480890f0dda19743ba4085821e021222ec053022e1294043445b8e42513491f955c887b0164015865a87c31a2c365438d87fe221a1bec6350c950dde9fd969286eb0ffc5b4436d897626a2131c68d04c50d061a092cb2586122c95b435b86b648a42b592c086b715a42b39236868b1a3c895434186824b1424792b48683128424492b8867f1a2c75c430f8f8e3952168c6ad02421d2c238426785ae17f2132c11b00ae57a2131c03304c5097e005800706d606ea100cf851cee121c7bf409f8e6a01742834049840253847c2809f1cee3e4410087bf0f7a1aac249825f089e1a84a3882650f7e53a4329872704ce0b44a14906900924232168c7bf1ffa01247f842678e961ccc800426589261aac02c88a484bf124c02c820104fe097c1328fe5201a407c1338255049e5cf401688f511f6227423e8cc5010e12d4086811b022a3acca4c8eea84cb0164755826484cf1a7c3de87830a565cf49e9843c84cb097c81e8265038207540e781c9205a3c947a885511091099612f903d1fd2124c355805904ce09941b64267915a22ac40288fb01123a4c9d580291d6e40d4792834509bd09962b2825f207a1a7c1008fe909261aac02c82651ea2099c82094c1205a0c3c75b82d111f611f404480291e4a0d14ae042d18f7e4eac32990350e4e0b42187c4930f7a1eec013811b1d26055423e903511f6194ca1487272072527cbac42678f7a1eec36083730f4909962b48803205a1e9c820425f89261aac02c830e84033dbc100809f1ced08067c8837504ce2134390889d11e6099410087ad068108067c8826504023e44133872111e6581c12f42d185825472132cf9104be124c133872111e6214c23e837504ca0b44aa3900485a30dd47c8826710a611f439088f304be124c13280572a92116c7c88375295e194c343874b0b420ddc8354265a7320cfa12fc2670e4223cc429847d109a22747c886ad06ea09941ad83e108ae0b4419f838d20be097c252942885a335441be868705a24014252919086b70d6c1f0c34107c23fa47fa8e7d20090f8610086ad2c521b24253849f0e6a097a1a0c7bd06821a7c3c1852b087a0f847f4443d8d12127ca8743e1a05a0e36253939886b713c41ad868505a20cfc3a48653094e3c7c83a435b8d5a0e341ad833e871b3c7c35083df079a17a42fb9601123a1574164838c84cb099c39088f310a611f47c886ad06ea1eb41328d5107c20df41d5837687c3015c342868705a2401484884a52a921384769437d86fa1294365874b1d850df67f890450d760f84834426586ea1eb4133872111e63e44356820104ca08047f4902506fa40e41f0c7350d91099e02b8f9106ea099c252849f09260eac1f08fe906ee3fc21f0d55129c60f841bb902506fa40e21bbc37719d50f8683490452c5a3bda1bbc04d07be0f341bb42d18d0a1a1c8488f1f20d5099e7c883751eea099c168845d27310b4601683e084cf3e44133843d08ba0b447cd445d80ae0dd47c882671eea23ec23e954911e65134a7195510d5a55741a985fd059e40e47778eb701461174a6a8f5100de11cc81294772a321594086950b010e00a479244738f7e1eec763445da0721efc3dd8ead20810b467c88267087a23d444e82010d5a08f4223950f0ede3e441338f75087a23ec23e802d0a96048447a889d00ae0804a878531198a55242fe82d129c61b9425584c70da910f6100962887c31a243de83410d3e1e0c295845d27a658a2133c2671ee90cfe35087bd06821e0c2ab854d1e3a13bc7fa426780ae3e44356837529c610f413390690e9604841f08341067e424c79c8687005211c636595430a950f8602b94e32aa23c0c350844f0d5a55743df85fb07c217c42f4823f08e6425c78990532b96) (ReplayFast.packedGroup 6 0xc5c1c9834a9da718344454ecf8c6a2cca765c42d29ed3b1e21680fb04613b0e0a29374914b18ec452471b8f221c6cb2a4ebf885a3a8a75ec5d11d393aee31a8acd01ee08ca007c0f3001d1c361ff861b2c961c349ba4eb7a71e511c54647a18a4a06b42cd479d8f421e743404eb583224902759d3e300165792386d72f1d061c3215fd70d057e249a757c3ad03f13ab631997308ab31574a8f85589d5318dc3e74ea38c6a53dc00782349d43103c78082289d3f026c0ff4e9d8c365b1a29cc60f02ba14e2749c1911f510afe463883685770aec15f83e28cef18cc084432b865619da268c6992abe51a426846b380e21aca05fc2ad017d3a0e0518043001d383e9c78db5878a087a591c7951645367602e94e299f71b5c38148ed80a623b25f1c07328012f76aa8946d2c810216029802701092ede3ca942296db146c313857096d318c4a634b338c3214343264b118c52468c3204b09825e526236cc6d9014e12ca007c00f27210dd6007837495fb003cae64af5801e401a578c00f16212bae007958e95c7003c7d74adf801e57d256ec00f1fb12b5e007944e95a3003c97c4acd801e3fda564c00f1ec12b1e0078ee29587003c7934aa5801e571254fc00f208d05e60078178952f003c7ee4a91801e3e8a3b1c00f0ec52a360078b68901f003c4074a51801e2cca519c00f2eb11b3e00786ce8e47003c3914a19801e294250bc00f2d6d27be0078ebc93d7003c77449c1801e3b6a4dac00f2e59266600793e8931b003cb9c4983801e4faa4bec00f2d5d246e007891a92a7003ca41484b801e51c2340c00f0d01008e007802290234ffc33684b290174ffca00866d0b26163426884692bda00242598544900b18dc3c987ce8cb31a1c32c926a8ee30e54a0d46538e960484b0c45bd8b7a194c86646918a9e5062346c04108cd14be0a281e1007a14ba33fc67f209e33ea33fc6eb0dd236d22b4c0490ad23e9475782af1ff919de0e28bdd176e065c5f14671813a00f411046699bd6224a1f0c6ab07c1197617587248ad3012432e85691f69197615582a91d9515ce39f868d00720aacba74569855a3aa22b3c13326ed131e088820088a714742df855887230f5c1e4834684030aa442540d1801e031c068411d801e0334a964101a44a43240e191de803b58c400e4079801e01e402740df80165322010c00f023a3c9a00ece091c1e16a45fa40178ada4ada007c9991d06037c00b800f003a1eec2f485f1013a0804a498100803b0e4422986170c32186c010800f02fe037c00e80e112a62704571898d15e22b421c8d4930c660e4454b445381be4ec41038811101608042638ac30ad228644c1444f816e44ba06fce8301be113c07483911465113e2b9865d0b961714a498021002e06dc229897d154a2a7c4f58191089e131c6ce89b4889f524c229897d0ae619742e28aa513d606440108017036e172c33b8669001e113c30d9695273e285c06a8a910d221c0c375925688a715cc1c8865d01be19fc33b86710cd2114c3dd86330faa1f3c1e98f450c8a159a2b9d49301be008400b8b6d15d61dc42e285cb0b462a344c18ac71586146c40289ef036e103c0c8857324661e143e38acd157b18cc3e74805a9262a3406f80e910092ace2f485f10c99288621587d4933f03ac4cf4a0b8ada4a221c7c41f071d27561fe96ea933f4a04a21490f81a60b0a1c7c38f2bdd207e20e89269023005c007809c8b4310943e844e587be3a4a228c48b094a43d2100c451089e080456b93b0898f1dc4010800f0ba2172c0bf44ab8b96060a06fc6770ce22db457580df1022168454b8b6d15d6037c40883918fba2bd2080c8051519037e5b68aeb0ee21744a4980df02022db4575850b09ca1be440f844f08a6186427383910dc6000c25584c7089e114c30c84e701621dc44538827270e243c559899f14164f5c2e28b08921f1dc43ee89eb12fa107449385c51549207ea4980df02022db4575850b09ca18643718003095626d43ee89d49017172c3b841018202202c06f8b6d15d61dc428886450c86207c9d883d5079a1102405c1010cee19c4405968f28fe1c92405c6770cd21c0c3ad80de8203040454b44c796da2bac33b86712cda1c92080c10116da2bac06f85110ace2af2080cb6d15d6003c00e80e10202131c4a9880b15a104063ee895309e2007400780e101be005c4cc890f15be1c5c5108101013a044a4cccb6d15d617443b8490f89ee2af2263c771228e19143218ea3098d212604d8e5a8d231a4454647999ea64f5a2d0c38d0e4912ee07d85a0897312ec25c914c81bf3a0c06f84f1293e20443cc884913811e663cc84e490931dc4a4f80df121e17444088451089e2af427a85cb109252748f0848123c5243e56e8ac90b9617444cc8811089e2bf4a4e8159121d2bc605b8159225d1e6633b86690dc61bec30c80030955037e74e8af1293e1dc40078453089e007474188110f32037c073850d232d3a7657886770cd21bf23ccc6770cd21bf43dd86331d3a18643228799258d3a7633b86690dfa114c22793b109da1e647c94e998df63b32578caf1293e51fc3f18a969d2f4a9cb3e92c69d2701241624ad788a2113c56b4e8396da2baa73ec0fb24dd26e630489b88acf159c228844f254e4ad424292c49b3b05648e54d9987d65cca6c3c5d70ae535460c780ed231d))) (q (ReplayFast.packedGroup 6 0x28c62df8b688f4318e43d044538c2e114a514c48b2269270e1e889c2868701cc1a146d989aa1b62272c3cd09c9287e0248f14941b104c9cd46f381b22a7a170c41305c10eeea238fd285c70eec1714179ab7e05e21dbc3b70de5281e2138ac693fb100c57a49f987ce292a193c3b7064d27c61fb8ed893bf00c4b1d49db8c7658424ebceff1f0d27461d0916884570e6c11549c387be2a423cec6370f3a1f4a4d8c42505e9003ea78800f24dd26ae290855a92f30a5c6e147f585f21fd24a3c0d72339242e4a38979146e005400f842b121629dc0da95351aa2279a4cfc42f07c5243e202890e9337266c3f187e1131e2a9a4cdc6790ce619ac33e8aad0fca3ef44c7c3ab036520060188801289525c64cf944323520b5c8cc496f92e225ba4c2c06129c64b7ca6a92d492ff103c5378efa92eb0e0c189903a926b0904121893490d30fc4434497193b6063c51a496d8a5259724b3c74f05e11fd637480ed0fe9258e1b091988207040c52b495f82ae3b5a49ac42f1269040e08187e514d5040ebab84350756040a1a7c34f0f5a0d1a4aac51b0a71252e2058d1e928b18cc58f49438a2254ca49ec6332dfd0abe780914d055e44ec155913e92730bdc21c490b8412242a49bc1890ae124d638b82ee925f1eac484490b8f7610c49de4907920e274449e830512bd241e4a38aad060e284a17dc2fb141a28dc1828a4c85f70bec50982ff14610bee17b82fb15591ba631490588b3b167451886e7143d167637586e915b50afe234855a8367524c081ca93139e19e4335800d003e19f411f859d0c36298c497878303064dd42028103117e1c0c0d982bf120e1bac4b6815b1451241e4c2815b15a50afe93b833125b506ce8f591ed0ee629843758a288207003400f89cf125e060c335867d0f06298c2ce8103126a25540d9815b04460afa2cec103139e19ac006801f0cfa05f4497878312ce242c48389ab14ce05642ce8a4114e5241e483815b02ae270a483c015003e47b43b98975164629040da8a7d120e27e2485c943126e25540ab890a925f040c30b85cb2d8e258c2e59697136106ce30d800d003e273c49785cb03064dd420285c50fc624e44a289430366277a4a2c61b26ea101400a867327ca19ac006846b003e4e7c00d894512be255404e894b01c6056c2858f12928b186c9ba83cd0cfa007c29482070cf2006c45f89450c6a59724a2c9f913e227f43758ab6927324f44eb81b38c6a06ca497c7e3125e5a5c576492f8dca24e20d9c61b1112081c4e7800d003e19f4b37864b0c9a060c2948f1d079a4dd2081c1030cd600344e7892f0b9611ac00f81830cfa1e0c0868015013a25144b8808312f2259c3ee81b30c66266a4b8c23f219642ac86290d90a66299a4a2c00d003e060c335867d0f0625fc52d8abf02b6242a497c10d001a005404e86790ce619ac33e864f0a1624bc57e8ab90b7b16f4b284103820604340d98633140d06ce30d8889040e273c006801f0cfa59bc3268183273e14a49ba83cd080a50bc2ff4103820618d4b3789cf1482259c4b88f21128a06ca081c103140d25c64ba8a9a8207273c086800d002a006c31989710c9a186404e80e10206044a4b3c9cf12ce263a4b8c9cf0c660434006801514e21864b63809d12e21eacab249718cf219cc4b84a71821a145a520c015003e18d462449718fa625c43e74a07928a2ab43ec8aae93c719e4335937f080a1becb2c49d186060c2451849cf876a5d5a4e3c3b51d3d26c63f1894513622c8c5388633150a59bc18983831f2a2bea4b1c7dd12c526c63f189451d3a273a4d0c61b111125d63ee8afe925f19cc00a93fe8f371e1c77e470b885e1c2a1bfc0150036258408241b38a56070452b89b11e12183c3b9882b118e5c3455081b314ee2904122c3131f2906ce1208245085206cc3cd837e857f1dcc15f892f0fba281a497c24123e6070400a801f164606d44f191d703260d844fe8793243d0afe1c4877323f2183433c8673081e0afc49787e3128a2c0c17a87931d5225c6217871e928b1f743f18b12925f1f7449781c1002a007c3198b232dfe06d4a9a91d7231a063c4a280ed146924be0e08015003e0e7c0da8a87031e475a418c6170b96191a2cec967003e00340be8673002a20c44d589b11342103c3068773057e1f744e389d10b8a2c8c3c981b50b3920c653187732b5a20c4497860f0cd619f42958783002a007c4b881b523ae25d40c78ef313cd25d61f88a770f861f8c3718ddd0a221d6a4b8c60f2b5a20ac463970d12e22a842e2879b073e1eca4b8c389073e47e24b3c97112ce25e43b98ef30fba25d4591899a9e4305640ad89aa9e3b19e400d86432d653c6631681911d413c4e7898f19240612648fd4f19890e12348fe4f13a15e42b424090b09e1b020c8014f09936256b454d4a738fba29ca58bc637162d29065208385070625e2520c971070e295a4fac9f501da29022ced3ff0b393c0e314862f1ca507360e690d09e030abc93b82a925210abe15782ad24d92986530877315a53bf618995049def0e0ca844ef387064e92777c09904a20a1a775ca9724dd3ba65c384ff8a0213fc5cd4ee7981214145924ee39dc642f492481cf23a53b8e77190b1039247da771c1c5038643c2519c2f314660bb276ec011000e038276dc79b2a7d3b5e15294729d7700440038eba8697) (q (ReplayFast.packedGroup 6 0x1514a9e402980a649e401791ab25b247bc7ce8f9f21b600a402c80bf2582022c25284a72c02502496492d10a921334afe8be281174a0c86d92d9022a52ac04586bb25bd045686d928300ae045496c40bfa1b60164941805725b247bc0148493017e0456964874b0242585a05fd2d923de00a402992791e3e4b740aa811b017d022e3568057009a0b5c9df82650d0a454496e84e305822c2202cd2d923de00a4029927900b24b7404592c102aa048408d92c9017f58ac8a8408b805e418c8d5405980a649e401791ab25b247bc02c92df05d61af436b827f2546073c09c92c9094a194a02cd2d900a649e439a805908fa23ec78f96272591016696c805324f247bc02c8f1f2591016625281210116073c13f92a280a700bc8d592d923de00d4012868b2506014c86d811525ba1a6402c88f5280e587c47291510546011c2718b0919f64b2452992de80b3436c012928325b204649608493067e016405f92c92c6e1cd48a892df014604bc3594119804a418c9414115a1b6009494192d9006a1cfc1a2940711ea02fc83192c0817f124c1f04053804a4a0c96c8053280e23d408a92dd0e7e418c05f92c0822b0094941868b144e4b2475c92c10d8611ea029d61f11ca0d148a882a325ba138ca69402f805e49e4012928325b247bc01a805325ba1cfc1a2940711ea4b640f380bf8d161aac3644053805e49e4012928325b247bc01a805305b24b7c35e82cf0d161a64270915102220284b0f82a91002211c25a847d08d2001c02093f321b60a44432836b246d014e05f90db00a6045416892dd09c24544263963702321cd4249800725be509496042d18e7e0d141558808817f009494180410232454405f81e7a9c24b0208cc68b0222028426382a910021cfc25a955f25b902fe355868b09c24b7439f974b068900be07592d923de1a8405f802f0052454486d828125060b54aa888530e4222ac47981e7258228a448e92c8817f046486d82810232436c35080eb25b24a0c16a9551109a214c3908807115623cc0f392c114524b245139409123a4b7425a91510222028405f41e7a5b24a0c35686a11f3a3e7c23d806d0d764b7c1788735050a079c36481430d0e4b7440592e083cf4a8c94192d923de48dc1bd81c506b20e2c5e692e129ae07e208cc6a1009a4b648f78f9d1f3e045408c81cf03860744951923725a209fc941955110a611f422e854b2592124c26b92c10b02592208cd6410ffa51345ee9283022a5024a7092c102aa28a496e84d9259101be012929680cb07848f740398b862f8a012c065258201bc86d92d900724b243a58119235658b496f82d7004a0434096820122a1009601292b300de436c03292c1023246acb1692df00724b2496c804100da091c13087f103ce12849684119804a4acc96c803925921d2c16a9551098e0464427915110ce1384185810585564b7201cc06f21b6019496092d90d5a1a2cabc92df0e6a00e489391aa807301bc86d806525820094959804100da091c13081310ede0a22012c06f21b600948d58105259204c401c4105804a46ac03292c1020a58b496f4105804a46ac03790db0d621ce4082836d22a255dc96c4105892e4b6201cc025235600e403790db00ca4b04abc92d925be0414472883f280e1c8447a89852a9648dc24d95d925a1041615182ab05524b748a884dd2bd5009603292c100de436c036824704c20174082915100760b44086957925be4b643f8802525a10b4601c82d125923ac496c42d180de436c082915100ba0b54075845700ca4b0403682612af2159c09992df05e2538c5b0884d280e0d1416e92dd054613745b180e508b22d9c74d9590820b017403790db00ca4b04b21883f0e42538c044d57925bd01be96c808925661a54015805700ca4b04356849f0ae601bc9df82d125ba0b3c96f8a112591022602b806525824b6404494e32aa24b7cb1691aa811300ac42694072c3e0d14043d15109c24b72037c0570d5a127c2fe8721010d019603292d90d16041404490db00560b444ef806f2591022696c81050d8e4b24044961f24ea20fa082d2d90d6e091c13084930916121424790db25924acc9688a85011201043f8961f00ce20fc8d587211d0d022696c824704c245440378493090a123c86d92b325a22a1401d84db0fe23b745aa96210c3e10142a7937480df454435b8065150e436c01580870e4228f42fe91ab059e04bc051810500de48dc22d91c70111021e015868b0ffa20fc479808728960c1c3654a878d16374c42ac7212bc255448d546c78d6e21548d592d90d163ae436388f32bc24542363c74b0d8d2a1635b8133026245448d582a900623a1c426940711ca4b620f3c06d048e098496c809d0d164efc14481e700c248da529c7350d4e090409084a514a657fc36592c100aa23ec91b847d1d06022c8f781d12ac2161c9684a7d85020b0494b928329a636748d54a77a89a51da297d1ef0a5e23d2539c1d1039647bc741923694e31e3c18f837894df001ca004a6b814e133ca184a67840e18dc28e84d31d35298e285864e94c308cc11885e31b69135e234846b09ae13342a085fe94b7002c00381ba94af082c4be92f0949b1c4ca5a4a4b8b9e52d41d087950e1e1c4c56b87b2940f0e545034a418b4a2db215dc049057522061fd88808aaf125c2ab4a3580ae55220a1c6a70285) (ReplayFast.packedGroup 6 0x1d6c085813b01aa1c0a032c10b02750036121823f010e243c3dd9493001a005400d861b1286019417d4087a926090400a823f010e186c045808926fa54cc2b3828a81171c2c09c4087a926021c044811b126a022a08dd535023628dc3f28a468237466c4a780ed0235022648389351281021ea4987bb040e005400f840513c6021c0448935036a54d4485813902860bf44fa896f231d050e3f2895a827354d48cd89f5129d040ebab9493131e014a02dd493137a04840458a93139e0484006801f00a65d5c1d5817d0206016c0ab87e51329016e11f8241051624d439386790ce619ac33e91dd23b2476c8f4868b0d5a1b2447a88f3280e1c84b0f8e87225e462c096837f00b504864c797568237279c3f28a0080cb10bc032411987ce25fa08ac3d30be61f52087c4b92285022e33c86730cd619f40458fe1154d041605d903f171503fe74b84b909dd02fe31885c5163d022e3f287e1155902263dd842b2779021e10384052779014e0298b0e80df18d449e8f5880cb2b7c0d940638f4e0d2202ec4550bfd01663f080a480af18d4285864c80a71f943ed8aae8073094c76640338eb21b5c3ad402f84b22bc2014c0ff01fa008c5688b0a804b44dc1474001a5b200a49598001093e436c24292c12af24b7c0198689252e1cd447e92d900524acc000849f21b61214960802524f24a5cabc849b25a200bc2c39237130a00e2017d2d900524acc000849f21b61214ac892c0804b014c951800100524acc96c8485258200cc24d92d1093e436c01281e903de48dc8f7943f107e1c84aed802e804b000401492b325b2125c96484852582127c86d806d0ace454494b92d900524acc000849f21b61214960957925be1a2439a802480a74b6401492b30002127c86d849725921214960957925be01b424d92d10d1207cc2b3929722a21cd41429279004b577c01282a910864a0c43386c3185a52ac8d5402d8d1e08d2000c053252e23ec23e88f30e42015c96080292566000486d802d25b223b48d5962d29564b7c36182672505015e01492b30002436cb1a92d880a700a495992d90d1252bc3668033258100dea70828e80674b64356802e80034b6401992c10d560004941802925660a041419279254600dcb9e940f0a5d00de91b806325b200a475592b2806700bc000c02925664b6494b800123561a24aa8872111e658a2000c05325ba4b6401492b30d124a5c00092c12eb64b7c01b92c90e9e1ab40988517096a13748a880330e9256a201bd2d90d5a00a495986891d721d2c479819510aa4542000d297006e00048d5403780524acc96c868900ba4efc044400180da01bc93c805325ba4a5c01f92d90d5a00a495986892c5a4b7c9df87352a96000403088f511e656a491b889d0e4212d453e9151032a576496492d1026200dc032809c80a701bc93c803f047e4b64356802925661a2402986cb11ea23cc44e872104c64544142929725465544a7591ab246e04b474195e523de226c9684053a5b21cfc94b404d83d23aca01cc281250500a601492d88057012c23440298052012cac992e10d0e00e4026805321b6015c93c802b2be6501c47a80592d524b740a192df011652bc043408b8926021e3ff92c080b3015c93c80390052564c970805321b600acaf9940711ea2114488832d0a56153c32c84a725a1015e014959300720e04b00854f0f69014e0268053050249e2029c05325a2013401c80292b264b8434380570052564c970832d2be60924018915109c2041494b4057a80e23d448c81e680a700a4ac992e100721a1c025854f286e5804b549297096a49e496e873f05560cb41248843280e240c47a8fd70dd90136014804d2506153cb00806f24f1013601c83810052564c3da40398052564c9708687254600e493c823f2c0214ac2a7828504fe4b4494b90db2506129c02b9629277e23cc47c88fb25be1c8446d847d2aa228d48d591512c5a3a0c539835b0b7100e695180292b264b84343804b007201bc9418283252e436c015804d0a9e50dcb5484b525ba0d1439f82ab1086501c48188f50dda195c365404d8506436c0159297007200a4968804d246e01540e5963708e6021a026c2410096051473c81e300ea0dac0dd80230c7201342a394e10b2d013602594370e0a50f201cc03900de4a0a01cc28321b6124c0f3402980524a5a017d4e1250500a601c92c125b200bc968848f00b21594014805324f247bcb00852b050a4a8c0e985b90502236453b9282805f01642b28039258200bc8d5802900a649e402692d923de535c9708687017e0a04964928309163ae4a72947680b300e4960802900a649e4026802f23564b648f7805929ae4b8405f92c90e96122c04540bf82620a1414095e525464a0c1c5923681174b64014805929ae4b84343803925821aac36588f30e424b64014805929ae4b84343805324f2502425a86a128aa14ac01c92c10d56013401791ab23de3e747cf828505024a8c941832f03e22154a7e923722a20d4c0f4810f03724b7411784d080b300a40299279050a1eda01cc02900a649e4350802f23564b648f78f9d1f3e58b42cf92df00724b2402c92d109425644968852b0aca0a1495181d3280650a202cc47b0d864a0c3528be30aca161c1429237298a4a8a01cc6a10b3e5024033804d02621334142809d2b2200e40fc85930a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154622684490d4914c6321861b2b3e593c10387bb099629ac2a1441780ae14c420b8635055659bc4e244178aa614c42a8844d089216744f689fb13463bfc1ff8ced13c259ec4b589e50b5e064c20b879b10fa15c22cec59d0d5633b457046ab8a6226fa2cec41d0aa614c42a8844d0892262c57089bf157606441ff85af0ae23bfcb3d88d714ca29ec43f879a8aa713bc572455189de18ac31789c9055627fa298c4ef0a621894315966f15ed14c62a880572d7a174427887d92d162bbc4a8850b0a622b3a2a8c057040613bc2a88af715822644355862b0aa627ecb9781890c2a170a2a9c62b083a154c4934551acde18d430a820313ee13bc226844b0c5e222c41a841d1316249c57245478a1a523229fc62b0b8513be2e284ee8a63184c2ce44ef89de015e02b8a9489df18c436a84ef0aa2254429884b50a7e193c4d8822d0dae193c11689b10a621f642a346d78fb2274a2a8c5510a611676223844d0896080c05b859c8aa312d429f89bf088e112c2a846cd8e764aea298c6310a62192a365c3610fd51b1e25680528a8f080c56584f5088e113422586e707f2130445a88bb2cc622344958b010a8e3d745048773110229d2361c203137d170e22684490b851ade937962d13b519e60798089117d14c630c8ace80af14c456786b70c32015c36185c50d86174457285a313ee19e44c546c38d6e298c2988ace8d6f1f8c577468591661a122fec4772802198c00384688a631f8c2988aee8ae711a4229407780ee4ffa298c5730bfa5a5c29845fd8bfa15cc74e46ab8d5616d42d78af68d5726442d389928ce711dc63386aa8a632aec4a88531137d0c2e202937d01924dd406c830a8cb3119c23280072ba117f63ee8af28ae7168c3ee85c50ae62c1c2fe8a090cf219ca2fec5730fba172c58085fd13a6186c3f18b151596168c31a85d1133a193432c851112c919663058447089a112c27b8685116222dc46284c10f8214d22fec5cb0fba19642b9c5d10b9615cc2d185fd13151a9622e96228bfb26fc2fe8ae08a6313dc29845738ae61a92355c71315791a9630d86330f7617142d187e3096a2c141aa85d1132e19e450280e908621a3ea7983bb1e9250c22b9c5d107a618ccb7f86110b8a168c1aa86950d1e103c352899312ee18b40cb85728d4b103c33c8ac5148a2a044ac84f70d0a03b40c79467115d1a3e1e986332dfe25ac4f6893b13ba13dc347469587a610c4a798f4900dd1a3e17e840d07a618ccb7f83ed0d1e10e41c3838913ca2954218902f29b51a3e30884470896224c44b88b71166130426186eb01621a149be8a1a8d0b111c224808309511a06aeb85368cfb0104036809c8cf318b42978e6527ad19ce2e8899c8cd729bc23346599602168c2e885fd1339195e1f583892ac63a52329c19313f117f6223844d0a0f183c0ac850729a1170e22e88d10ae116e6414947c8b3f186402b4531888e112c7ff86130a61167646e84c28b273a744df454b8c5a0814226844b0b523b4c2a54581889a11243c385788ae70814226844b0bc220f41144553906e1fcc297454b91a214ba2a4ca9513622b922a3c62f15e514fe30a8611137514eeb2688de8a5f113422481910ae113be278864e89c714ec2eb853e89bb36040768cd4847307c411c44d1852e0f1c18e82c52776011401144b9849e4f42239ce9528163bf222ec44b089a222a087c11d2b3a02ba07fc0ff021d116e31a824904690f8626c95ec87a7186c4a143758aa60dd21c5c405043d0dfe2e8837c86eb3cac75481b880530cc4014436d8eba56ba014cfab04990036006802886d7003452b4359801a1e721a2c00d1495003e006800e867f0034741432f801a3aea185c00d1d7d0bee0068ea285bb003477542d1801a3ada155c00d0e190476006811c81a300340684021801a0082154c00d06e9099e00689fc84cb00347a24263801a2baa12cc00d15b9092e0068ad6849300345684243801a2b32120c00d159108fe0068a06845f00345614217801a2a920f9c00d0de505e6006817883e3003454b41e7801a1d8a0dac00d151906ce006880e832b00345284155801a285a0a1c00d13dd04e600689ea824300344e0411b801a39c2081c00d136903060068998811700344c64089801a260a043c00d12f901960068a1880c3003448d405b801a23fa029c00d0d01008e006802280630184a80401f8a36516200dc21904360f1400ac5e30469003600681212926005400f89cf189a014a006c00d0486016c11f8103139e021c48786790cd6006c30d89430dfa022c286859d2521006e121805b047e040c4e78087121e19e43358015003600c437e8703126a035428780648063273c02d9493048608fc0818087121e0904018814302aa046a018c9cf00b600349488243047e040c043890f251600c406a80890b3900c60069291047e49b402d8103139e021c086820f227e046c018824b097a0302006c24300b608fc08189cf010e243c3dd9493040e19e4335800d0272188438181430236085c9de842f05f61d6c120823f02ab04cc1454139939e016c081800d010e04e4045414394261f945154139a926090c11f890f0cf219ac12080150516159c098821f078a0bb417d850f0e062b9c08d87e51425046e11f82ae8117273c02d949302065d5c4cd8089848608fc043890f0cf219ac00a801b126a) (ReplayFast.packedGroup 6 0x54c223844d089612a429b88c31192233446788bb0ff21a1405880d30c5627cc26089d88c57034c06180b100ae1a0412194270d6e170c3158ad88d0b05ac0af816902a6015c3768a0314da1a1435287731506078c4ba843f15511bb60af8169089229040c486a50fca1f6c4f486d79a162822352c68114c112a602b8af913f61a0493784a88037015c00d8af913f61a94b9a86c38fca2a72352c0cd01861a9435b401b80ae006c56c8a030d860334061862b0d4a2aa2361c057088e1134b70821914da10143b98a2d0d5714d4a2b8e208c57015c223844b0162033406180d3048628b476386eb1492132442e970080371aac313844d08921adcb7086c311a215c40c4801b0c551b0e223844d118a14d43b987e514b11ade06680c30c56090ca7987db0fca2ac2355c447089a1124225959f2e6a178c05880cd0186034c35289d913e61bac26488b5119e579c3ed87852e622822352c243002914ee15486030c5a081402b8447089a112c29d93a12dc228fc30080b1111a22d4b3485c30fca28b42608ad88b87111c2258a1509822a3a29dc62d040a19e430385810b860ffc0cb86a50a7659ec52a46a587fe591c53f467980ae2be429d8a6c8c070aa43108603144621ac06a93a1117e40cc0af841f073219e4315441f843e0f1434082311c1e068420f82428d0303dc3404685ae4a0edc340c0f3004519e63138581840a1f942c0460385520e64313860319da19e434087e512911a06102844b089a181c44588eb19da1f943208501151519e63018ced073215d4315c7e513d115d60b6821d206615d2301cae10732189cadf90330b27111c532853b0ee63dec9c98f988b032a7429d8a588aeb5c0c1e380cb20ee090c01183c50b9e3ec4118456f885a07c411845538606046229dc447089a112c30687730a751546223844d0896180c340454b848653ca154c2a913150fee1db84290c3e08c49c781ab0bde04740878440876f03dcb8f42a9937e0e641db83fb055214fe3f28a9489df00544fd42a983120644223844913ee108c11894f3046a178cacf84a9055201cc952854f256d12a63ed8b00877f1f6c4b243b787320edc1df84a903ae27da1dbc399095213ba1b3c3b706cd13be3f28627089227a430387db0b862ac435b8f8089831bac26442d18c760b421dfc4a9077e1f944d943bf9346181c26089d30c76112422686270ae2235c43f90952e6226bc3c28551077e3bf444089ac89831b0c29f44a98c4e081430385c288830224a93441f8bde043a20bc0f70cf10b461ff842305a1005621180152b3d0fee2a589bf13ee0e643f281d715290e6602b8ae8871f0624a794057871e2bcc02b8ead084a0fec1cc87ab2d950e661cc89be87f7164c1ccc553071e0fec31684a9098213bc1cc819113390e6602b838f07f612a4260862d09de065c544841f0312105c30782030732591c1e3844106f113be20b860f0406170a260c62d082e183c101805708823ab2254c057082e169c2d48acb13025bc45918a5d2b9e29e21fdc057082e12a44f683fb0b5259a44c044a9882e169c4fb83fb871e2bcc02b841708925cbc0c4860f088e113475687850aea2344462853702b205744c596f114c90e3e02b8417088e11342a9862b0982080c30786a511860e3c1fd85a70a7e154429b853503121e1c0a9815d0eda5cbc4f2888313c10fee315845d11a2015c20b89ed2e5e062429f85810b5229e4b3f8980871f154c31584170982183c101845d106a1a944138057083a249c1c789811df656b453c96d114b90e3e260841d0aa618ac20b860f0406117441a89270d4a230c457820f07f6015c223844d0892169c254853f0aa214dc03e8189032e1e140a9838f076607d2260c9bf0982186427785530c560fec02b8417088e1134155959f10d6054c35589ed1276169c2b7853712d61a1446446ab80ae130430c959f02a613bc2a98417088e113410286a5118614dc2d38aba898313bc2a9862b00ae105c2608ab51376169c30d82ab0ade27cc2a58986898313bc2a9862b00ae105c223844d0d56081426088b51172233c46386d70c360aacacf89ed02a6169c29b46d780ae105c2268449136e268c2d389372e5d13061fd8057088e112c26084c30dd602c4b2789a51a6a268a355c4ef0aa60fec02b844708961a9445a84c109861b8c37580b12c9e26941fe859dab8628ba277c60d082d0fee20b860d09e20feca998af309e20fec27785528adf015c20b8447089a1124acf83ff02a6591c2b744ef8c9a18d4312864f0b46015c20b8447089a1124b5e84ef0b3a567c1ff81532cf615be29b88c3119e1a942b782050f0e27922cec9a312d208142ce44ef80ae105c10184ef0aa2170c20f839b2cf61e140c4833a89df111c226844b0406237c2a888c70f0e14dc0ac897687f713c432785a309de0fea1c7c057082e25a44bb815d071e25ca220c7850aa10fee30c8acf0c36015c20b89bf15e61094a3f8441144a0fecb388a6489df186c36184f109de1aac3158ae48d57015c20b84ef088e113422588df118e14dc35581892e5e1b5c4e489a32d7a06444b446d7882e1134223844b11be231c29a876d0a6e054c02b815902ba1b5c2a887872d7a25cc44189768daf13bcb5e89928d57105c277853f13925af40ac89928d4b1134225862b1119105e20b8ae12cca2bca2cec1910b85)) (q (ReplayFast.packedGroup 6 0x38d45cb947d104e4e1c33c85dd19be398c51c82b31bcd17765cb867928fa20b445d8827270e02dc30a86e70fb21e6c67085dd287237a41cd93c50e02317a33cd47d105a22ec4139387016e185431983551c9a1e6c2ee8cd128723762210c4210b3a2e5c31a88812cde5a3c33f80b7016a349a093cb9718d616743b1876f0e4202dc33c81270fb21c346c6476f8c2a10943198ead06aa1e143b78d771992375420c818f08e60e8c6d8476f8c660d545cb861528fa02dc413882d270e22ec668876f0bba39343cdc6e728a51dbe82c94391aa91d8e5cb8c6b0b3a18d4211972f110259bc33f80b70e420d54b9f467f830228bc38080e5229a44bc0ab867e8e4338fc3ec8e4081ff03fc74b470d9eda1f6441a85b91c7d1c2e0ab81591b791bf6306877316991bce3d584428ddb0be414a89f08257020c09546d782b2541a368ceed016a0c1c416881901065482361d379114d0aae5cb82ab1bfe0ffc1c6810719a213f4b3d81b92b42463a35bc7d91c9d13f60768d7c824f398c72084fd1cc6363c72083010c221b9c0934685835e5914092467999c21f6466f463fac4250dca6c412781da049c4098815270e22dcb3a9058855716741558dfe8c57185474a43b983e255f2172c3b905c9180e218863b288e53ccb7f95831eb117866ff85db8fba393a2e1ceed28fa349a2d8c65f0d8209b43d2459d9c96524c2c9c7e51bfd160618195f68af33db451c8d548aa31f8472645318ba25b1a297c4c52c9e186c10387bb0c66132c75695331d3a29ac29896df0bfd13b62168ecb046a066c0f844d18c36592c9ba8043098710a422d80a329ed12f60aa84d088bb1e4455e444d906a20dc3f488791e45112e25c87b6889310043be825b0dee0b1cb0586a30eb6010c26d9490888f1bac082443f987250e21dfc61b06fd0e662e58b1e85e7050c17942d1849e5c2a109c69d08c9078e04d81fa802b005421f8af2802b00543f08398802b0efc1cc80150c4e18a426189e9136227fa00ac3bf04260b440f1801504060e64304844b089a178441e8ae51df627da168c4c3002a080c1cc860908ba23444848785089a11241684213877e00541cc8609040629ec1aa90952876189422e88d1088e2bbc1aa86250bde1e54a5b94b5287610ac389870f0425111e1cc83a1073625ec55189e90b5a14ba109c015073218241fc844b089a080c446882704261174468892311d2230c29f87b10eda1f0c22380530ef2154457b95ad14d1111e371876d016200541cc8609088e113434e87b709da168c3208535097a2b522a8c44d089229c40c485710b461eda29fc24b0f6114ee2e783ad0efe1ee2264c7970f1a014a254c29d04910e3e340938e85a30e3c2bc40db8132350402bc0930045005602b8ae9002a26fa065c0cb01b6008a00ac0150fb612a416884c90a7616cc2d68b0113622bda29dc99d132226c42d2899289930b4426487e512f513262d986c285a3181c3f2863f05a225ec2db8a8a85a30ffcb3d898b089a112c2db85ad05a214ec4d889ff09922a0229dc44d0896282454484c9840a1b44a1c42d185a22b2a261c43105ea2b92007c431001d12a62c080150fb614fc2a8876d0b2612d4303844708964fbc6769703016214ec2ce892b1176132426186eb09f612a22cec7e51c42285229dc607089a112c10286290a7515462c98ced20ba1f942a845939602342c3614581802a1f6c2d887e51596342c54a453f8b021f9429f859311ce167431489b113d1167647386370c0e111c226844b13622a7454789e90c4256fc1028a59111a1e4c3b988c30a7a054cad393748b272c042d88aca8a7f14fc6858b070b4a2c022c0cced043a5c0c1e687e515622a3c5338551954616ac54544a9a7de0874b81893f095227622a4c21d2e0612a61e383c5019a030c254441f917e0354310903302be107a29fcaa30b4a2a72277c6390a3a187c1038233271e383c08183d52a9d005600a843f8fb60e6200ac01515e615241dfc0570fca2ba21d2c1a50b9205ac75742a98a4a06b40b2959a83c726c454a401b8e26201200ac9bf0552180c00d80150a7e0e6200ac05715d2078cb9a8ced0bb60efc4a885db159e189cb9a80b1088e1134224844b09f6130c45a88b9119e22344638a41040a14d40c4876d0ee600541d289e0877f189c0588447089a1124225895715aa13ec26188b5119e22342b88205031213ba0f1c5db088e1134225816902da05ac21f83bf03c602c41cc86270aa22b5427d84c3116a223410281d713f515461cc86270b2510fe1cc816d02d6054c2ed86270b021b0c223844d089214dc46188cf2bce1e143f287db13d2242455841e382da054c02b83bf03c62b6456a86270aa208140eb89f2877f015c4ae8d0b077d078e1ff816b02da054c2ed8057088e11340f18af914da14dc3b988c7125238845a68a2d0dc616720f1d3d90bc6176c226844b0c4e13ec0f1843f040a331221fc7db0dad078e211823503c610fa00dc6030552006c67693ef043a5c0c1e383c5019a030c25485c30bb7015c303861115b1170e0588057088e113422585c315b2280c51682050c5a1bac44688b50991170e058844d0896189c35b82050a771f9444688b50b8507d6260809b03e913060ce81a7023912a683b8681048608c200dc2a90c0614ec00d86010baa176c30393a10cf1006e00d815f02d2) (q (ReplayFast.packedGroup 6 0x359241fd38f07a220fc707493f9f961df4029493b80763d0a49bc30916ba0c0c67a493585120a3c01f809c80f30a5c03c484390861ec23ffd5110ffd24aea048b790589248e8d9811721cd19464a982c286b310941ac44bd9242244218fc2850ca20b0a03cc279063e01e41f1408d800602343718e68863f0c7c13d84bc8cab1eec32a491bac720a3a1c8c24f07224eda48cc51d1236246404e491b808200f42ad491980d201b4b4646fb85920ad437d491184a60a2a485c4db058d241e66b80ed1b05074e0e490aa80e301c4033828e837b06f485590c903a6434239fc6632b551cd6987872f26c21cd49b4472f8e5e1cfc9b142bf8ef60afa481cedd26ed1c963ac80330e4923fe5e988fd81da2eea419c62910661ba2401d57f100523ee01185db015d0e2e14c838a91f350e46a948f58fca2dea479d3cd1699228e1898157114523b61da867a91cb1f9446fc7db1c092376253849b21ed16de2db8b1088970eac22548db8fca1f6c3f08e1891b331647058b4f17ed235e2808df091a3141470148b1916232ca464c77d0f7122ee1d5941c91730a6c9ca48b785fa360a45ac5c10a3a18dc3c98b1711673aa49d68596916303b46ae48af8b36165c0d4942489931704a2885c10f2e1322456d601058d13fe27f85051c5122ae3c187ae913b22744558485115922ae95c849f2199227695292ab0926432a44dc20b202509161c18244800b001459c8b2702ae2dca446d6012d520b2a445c7bb052e267a441c0ed1af521fe17e830917b121f60c78ea08db71b6c42ec0ab096521561279380908f1794ae94845ae32155c6759324869b0eac1a6425d84ba0b1a11cc42d0471148e291859a9087198c3c144c98a3a092c26484612d7120fe2f380ae902b0a5c40a483da9c258b49e54287873e0a1a40bc0190a4a597240ac4051fd5201e0d488068bb703242ed480f852e0b0a405c09d2bca019c11944fb89f637e21d7c1a9075d202638b8fb2900f067c0114801833e057c0fc47ff92a60f8a3fec7db0fc2306a1c5c0c9015e179c1c547f18b921984b9181a528c21e84a5e80730bca008c051838a8fdf01cc01147ed880a42223f5c27105151d96009800703051c863c2843e8e1b09b41ce93b48cff06ccb2a45db81b2008a2e1d4150cfd16c63c5822e8b03056c0ed430b8eca05342944127975a1c5c2178f050fa21e2c0aa406f80de049c5cb85c3061659a42c085db127a17441da85b12afe1ee43db877d0272050c3ac850b0e06585414f87a50dcf109cb6645b1876a55fc3dc85b10f6d1b4636087a48bb71c3437345818b021c82185c1272cd20c2c36885c31bfe24f42ed479d84de024c72d479b876a49ea368cb9700de049c2e186d10f361e743ee8dfe8f370ed42e887b90f6e55fc59187910f360554125870f0ea51e7670982fd1b1d1e6e1da87b708961ee4abf923b27a11dbead881b28ec705543a9472199e20bf4688471f924219ea0f8c42d052e1014330802d0ade07c41219487271d00b60cd815f00590c2e0378b97061637fa386c303060e3842373cd11061234f2368c6d11ac20c246c646d185fa0c04708469588465b922f0c5d10da906be30c837e80df049cb3485c300de178449e81ae80df170c09381af1bfe1a542ed806f172e17444a284fd1c6a02dc36184f71c4901be5cb843100de002493780eb2d9e2e042e8864f08ce13c494386c3251a4a3c05b849b1c3d1a566ff85db0b86049c75e8c6a835f06bc6ff42b3856638443ec8e128b871a5421a85c28d6f05c40fc40db81b65cea34ac5931c951986202957a8bbb396ca4a87b689fb13f466845c3824e59a46ff43678e3e3caa172c16901b25cd2095c12b044a1e1441c9387157a2184448870705c904ae2078387031e089441c8837270e218443c889106cd049e60281270b3a04ac3ee8e4f0fc624f472643998f7a5082185c3091c990aae30d830a825704ac093859d07325b3c2ed412b824e2e5c2ce839902560aac2ee85c28557167409382ab0731005600a86608cff0054a194679802a1fba2bcc0150fd90aae15587dd18d615e4727412b82562e5c71a8fff0bbb20a44498d7d07da103417e84390fba0e1c7278b231bb104ae09582ab87da1f746be8e4f172e2c8c17e82ab19a219e49c3889108720e1c6ec412b9c6a2e5c3ee812b186e363c2bccb230d2904ae63582fd0c6a186c202812b09a259bc9ba88170d2a38c472c8153104a37a41c38f0c82574df4058812b1c490e660d7812685671f8c3ee8e628557103c2068c94835f1f8c7264127980a0aac6ff859d024e0acc0d7968f127a167c5cb8c6b27b60e64413938719a2594c2ee43998c2a3a547768cfe835f167463581270566167c5cb86150af2334427e867f035e20d44148e951dda2d3ca398cff1a66054c3bf83990b9617b4a9e467f8c660d5469690230cf115e628584218df21d6a159cc6b05661adc72642b39c9a38945cb947f0da234b20d7c1af1c9d049e71a81270b3a31ac2bc893d172e51f405b882708424e1c66885dd0566393a2eece4f147237622bcce35172e51f405b8827105a4e1c42d84210cfe33442bc91550bba1bb46c784fd035d15e62bc8de91b1e1054785467f972e18cc1aa8cd10cf313f46be8dd908323c1a2eeccf11eda34fa210c63508462204517966f01ca0604385912e824f049c635859d0842) (ReplayFast.packedGroup 6 0x1a3e3ec87dd17ed1a1e31d84310f761a3a0dac1b529261f946fc4605870a0a861508e948baf175c3fd40618f7610c431d806129e6511c9378f4914b62b7c05480e880531a4c01443b7832606446524175a9e60edc93781ab023a05d4340455189f230fc0ad8c6289f3055c0ac8dae895306d43ed8e3a87eb0e1c43e43e987120f9c21c41b58fca06d2152c3e9081a24e20dac7e1036a0a9470143e58fc2316215bc8270326233c7ab42a5856e075c3f082a5056e06d44a883f51c9a16b41f29095110253cc6dc88851bba06243a243e58b5a189c44083e487eb51fc15242b78fc206d415282b72cce380a1decd310dd648c215bc2a5036a0adc196c7e11c050c363f08cba856f0adc4a885510b5a189c302830d065a20a447589830c810cb63f0897a861b1544254898909f206442d68605110a0c346988db907ea20b4b52885b077a0cb2254c7e1131216b431383e5935e181432088eb105226e45c58d02856f25442a885ad0c4e18148aa8989056e0f9441488eb0c8213e46138c9f137632aa1f2c7e109510ade2d6860503220adc31384f9131620d4414830d89f218144428e951b710ade58884150fc23772152c1b504b50a860ab82a484b71f843ed8e54836b26f40da8603137a06d484a949312a224243c280e90e1e258431d843104121eec30294f303123d2452d84b304b60184937944707760a84340861f15be052cb1883e307ca0adc18688211b3e371c2c08dfc861b233c48b8dfc856f35846888da31b96381c20982951291096e4de81b512a24254a4989611242181412d830d1aba3144686833b01760fd43758295105a216c15b824707560a2219dc96918a10c3684a80e90e1e2584484843104121eec4a8840729e63d241b8960e84b742544b0825b12e637fc31385ad0c8223a447588751052268c486424987fa4f720dac951036a0c34037863d137a092438b881b128252d41a884410a2a48aa124c951036a0c34124806e861b26f40da9667131251fc072895100de16b41869653037248b48998687067602e45a446878de6206a19dc107120a463c0768b3716e21d145ba430d8312064c0c88ca7084a1e54b3d839b067506d64a889bd036a599c6ff830d0b5a189c30289730c8223a49c38dc71df632ca279d66719650c36b338dff2d86092665981910c0a357420c84f31be106d64a889bd049206d44c481b91bfe11042d6922d021a1c9c47c82cf0e2e206c91987a7244648d491786a70d0e0c34a3286c891f326f40da8249131225446ff84410b5a189c3028cb312de190458888e908324e1c47c424992a206d44de9493049111060c981911941092630289870c4e16b4124812712e6110432042498c0a09224c3cc55196e368c6e58629130911064748987270e311c77d8c22836b26f44a8863d036a0fee3ca94b5072a1c3c38989ac836b18140da8795103637fc124cc511966367c4d48d5c836b18f41154089876e0fec07981b5088202241e380cd023a0924b4d49c182421ec2196c0bb0dd64ee415b8157065a3b5a4dfc7731d1126f6a4988de931b1a044c649bb83261d124dbc19308e5257e0dc922c91df20ec4998aaa8e8b0e144af46a38e8a2d42030c40501a60182224c71300a5096e0f3877d0dee1a8c477825b0892003cb0549b58c7610c4805926e9367064c0c88b40935f1f84637470b8e1631040ad8c7084570e6c1158795296a1af438789ad8a7e174c3db4061a9e649bc52d8061043126963dd842f20aa0a5c20089012d3a03d41b580872e9a2b8a4d1c19312121e146cf94e71dfa104c619490d9b2e539c62244a9984e3a5464f400d873e09b4012800d121a12a41584327864e37aa4cfc815001a25da4cec5ad1395263611982770269261e475898d130d09e614e83c90c3e088413c80f90111266e52f8444933316542c387ae8b030e142c0425584aa0a424cbc7db1815265638a951a932709b41464991965a02ec59e498f81ea03e40114079809201e213cc42705e25ca413c8088905f18a4417498d91d223ac9c3882928723a545c58cf6930f20a44c3498ba87237724c3ce95171631f24c2c18f082a25aa4c1c4f919a9221627c8c6e86530fdc3758b8b0176209c41693b9110a216c194482f8b66283a2dbc203105e5c6a279c4f30b6d2546a498950930351fc69240b98172307247cc8f917a525fe26f8754887b1a2c249843c8dbf1b7c259497d97fe1164608497b991a2e2c6134905920a02dc05c8c28920b24145984953816e02e461746df8dbe0f8a4a0c4fb16f524de4838b9c91f7254c47d47459282043449b472f8e8a1cba27fc4ff1dd1228e1f888a28e1b109c38647ed87521fb222dc42908b5111646d844480b31c9c02c4977852e2432046c10d01191ac62188a0c85b70e0c16d40158d6200520f9c2c103e525d6304864082f3081c0bc49518fca25444b9cdf912df13cc6f8496b82ae541a4b4cb8b1a1925463f2895092cb24fc4aec3ab0f6125464a888de92b71f6c70649518c0e25445f78cb305ea1024a1d8dc7031e2c442d988b51bf925663148cb292a31f944a8495797822e2c5d4495194be237a4a7c1591b411a96081823489df187c31c84ef019a383a154c63905521a9406680c30d02040c11949498ee60e14189815b0bbd1a9631c82a902ea1a940818681107d05d620181750431250668682f9060e)))) (q (q (ReplayFast.packedGroup 6 0x6440da8607162213c449388351052189c2b287db0efe15dca8388a702a602c42b08e0508c21dfc31e83fb037248d43e092310dde06cc4ae45779dfe31421abccb306ae10644938835105215dc46c8c528aef249c41a8829169e31421abc1b526fe32cc0c885ad0832249c41b88250c7a06d4ade815303b226743038b110fe620d410286271372256c68783fb052a0fdc6e487e906ae15dc2468df29373181c4938837104a20d44628e930f0a159431e899d2e1a0e043b685d30f651bd61d5875b0dde1bd44dc49ef8fca1f845fb48dfa926237a04ac2f92959023e04a808e92cb0cfc0fe48df8b2627943f2896511bd246e48d875887830e541e049658f26006c402870f12c927a6045875a927f1e4c00d88050e1e24fc3d749e58fc21f947014989832e2c420fac16b03ea5b82450c3ad0036228440288d58e1e24fa450c5c9114104de6a5813713121f6c6c143fba8760fea20bc8b116bd0c8e46a9726826f1f946ae400f8a1e003a044c089082e059c11893e3026d0aee19182ba8ed31da419148818fca367a370d157051d0ade825970680c31f940308d9f076201843f284431b3d07961e486e080c3220403093c10fca0cb44408061075a079c46494f303ca48e2030c8810fca27bc4c48bef131218ec21887bb0c7a297c03081b513d237fc15b861d13ca03a44848db307750ade31e89e521020ada4f4c9e9036923665a78dfc856f189c3f08dcf11b20adc70549ef9fce22024f6c5a50b5637ca440c7e51102237a007c0d5117e003c01e813e93d7101c054497fac7225fa0bac0d70df258f44a3406182ea01824f4c50f03ce1bd43ad42598a1e56e20b0c5c902c103369d096e1019a030c12c416182c205bc0b081a5012a07da452c3ab04ae37d2282c5051b0115d62828c6e86cf53cc0cd926f11ce18ec3dd82090c4215d445280ab0bfe14a4333866f0cea1e2c0f3836693cf56fc94a96e085a708140c7844d044a0b5416996d48843143c2104799881e1e62153c205082a3bec41a88290fd20a9c45349e5a12a1112054c2090f7610c4074890924de02a4a79413b8a1e035409d46578c2a195a274c08b09d1278e3ca94b50f621c3c389824a93c31c5c3ac49df8a1e0354b8442e390be0b8a363d50d0cc64f3a277c41709dd13a6274941f08c21b1a4e5c8dd139527761e3815093b7002c00381be828f051c0b6840707c502a6054958491bb276c46e890493b7125425084a321f5276696690d503a247aa4e9d1e72396072c85549cfa22258342479102939746b488749c9aa5e3fbc3c148cb80122cba45ec7d50fa217b42f187a90ab921c635c805289c70cdc22c85b510e222f427142cbabda0b2a13ac27500a50586b9181610d01096612185e50bc608d411983cf01ee1a0412c815090f721ec46549c581ea5ca24dec31d02c65a6a2ebc15703b6175c150482181364e5a32ac51d0ca9175e2eb8820927324e402949b983661ec21b2c62f06c926be3168e4a8183058c06080d12b1926b62d4973293470e249d983e893170f5c18d8a32930f091cb85497ba4de53cc49080f30486025472d4219880a1984069821912f6057c4c7421b82d2086a309c0b10c25260e0d285c903f913062e7970302da13040fc497d84da35044bb839d12f9023e047802292fb03e407a8eef004525ee04d813492df52d43ca83a10b9e085c3d94969845e5be2173c2e71b89255e0cb8be88d0f2c8c34346a58c721a924a0cc0b17d21e1c602401fa926007a49dc6352cdd0d762978c0a86530a54194401f980e20b41ae801e9273109c136839f02424ed247ec2410b2d23e630b855c91df23bc77d401f803e3002308c6f70eb5007e00f8bee81cf1dcc29c401f980e20b4073801f0fba23e43088bdb0c062ed2308c8f90c220bf447e8c0b1646079c49086f704a60b1c49d828a91fb184408388fd233523e65e98223164a216e17e94a28c232cac3018b18803f301c41680e70fba14443ad86f10dee1b8c3ac969507da007c30883ab20ce4ea4768461198161bc437b87bb0c66052c0d994cf02aa0f3ca358be118061dcc42d401f8c222c8c1cf81210f621edc3b685a30b8a172c3e18c15182225f400f40e7980e20b41ae80e690af5564b83435d86ba2fba3d3c8f908ed1176af6875a86bb1f7449e8c0a85c3100c76a8165023a087a073cc07105a039c5f7810518022f4c5f78603178e0fb414a82f716462c94376885711fa2eec1708be882971c4c22e40e7905a301c0738bef020b1f7460540e78a220f4c082894324de5a5c30b80f3180203a4387926f1e6e53cc4848589086218cca2382090f762c8c0f387ab0f4e55bc52d835d0296119c07383e301fe580c203410598020f4c59181051782255c5da8ba9179a1bac41380bb270e4ee477d876d17aa17143c987ae820b2fbc1e98bc70dd604145d74669881a0e0c18986690549247e49c8737123d24e6949874925a9184e309965a921b0c141848b1a859758741654905a6664d7424e911091f32f8c43e47098e122f4a442cbab17e205745ef487d8d76538417847098e12302a17fc2ff179e21fc58e42ff85fe0c04590485b97de2ebc5f48ef3180520b6a4987fa8a5f3ab431984cb0f76081c30d964f0a5e1b54a998a6b2e1d1fee5f787e318111a1e0748a5f0c361a1a3a2c79315791a9e03a828c8d271a3c5fc87e31835) (q (ReplayFast.packedGroup 6 0x371c6fe821507021eda194c7fd1bf20ca46198d5f2ce233a2194c20518a20ca4686419f8fca067c0878dfe833f17242ad82f5078a18dc0cf81a9023a087c2f288ae8abf10544c4453593de196c2734173885e157c0b98fbb11e21a844b444c18fca369a257cbbf072632aa0dac1b51811043ea49810e87cb2f6461d83938b5a26ea1b8c77306e10de63048c0f1bc616b40f143718b4a25521abc9db0add043e08789e4867b1f94469433b8fca0f92087d493021d09664428219129d08c6a00964900e608c2087c10f11c908660ab815b18a5045677d8197040a0f9c08c838306261132087c115021e09643f280f50c0e08642648c5117de16b419d8d9f03225a940f189a9054210246a783810eae52d43ca870f0a7d0cee0c88627067604dc6d084190dad0cee74a89a91056357c463894884b31f94087811504b20d5c19d8421080e32cc21080a88677045410c425992c213240da84ae83c7064c30240e78a36039a08ac7e5022a043c0f1850f04b20e8421583450f2a29344f687b10eda31446fe851b0a72367c7dd89e884b3081430384210992143c2b28c511aba34344df8df11b8e0fe420c8295032e3bec5888835106e23143f487f30626367c29d8dfd0a36290424085350eda1bd20f1c10f022a132426041478a1e026c12c83b512350456087833d022a1f9419d41158e2e045440d878b2d86049c21787bb0b9e14ec0fd8407053e529c0a38371117a078a19dc33d024e0cea19ec86b067a0d143f286070aca25cc4df86270726190219ec7e511b621ac08786070c4e27b44b9864111d223ac9c388291df6371c1d0842b296a1e543d8833d031208a420c867f18650cf61bd8a7106f21b3c1e383d7067a0b1246dc7e50677043c4f686070c4e25cc19d864090d7236c4b0886a89831304659497bab22500448bc0730269236e08784c110d71f9465947fd983e32c465a967118fd1306030825d064a27aa254c7130eb1043e08784a910d62792254c8db021e130425487fc91b7043c48b966911b525763b986eb11e5245e68587e5021e0cb2469c7e11a29043e08788d310d62392469c10f0952265cb34810f11c91aae3b986aa821f1f9446984c10a1e03542b2863d021e1e544fa85d309d30e7c3db410f8982143c06a810f113e0f1c1e283c90eae4e54125942d09d1043e08788d306ae1304007966717de371c6cf8dfd105e32ca469c9df09811d5e3c8950289831304b3387e5043113063f2810f098213ce84a897a898313cc08796670c0e189c2b289731aba37e44df8df10832190458888eb032e23146e384c103ea37f46cf851b0ee63b92087c7e5071a043c19644e78fc2369a09dc7e11c15043e09d838d021e132410cc1b517dd043e09d96ff0bde178c2f6881b0f0a1c5c087838d04324e842738d9f196637e468686eb2d86371c1b381971bfa245c46986fc89cf03542878a232066139cb54875686cf0d9cb81413b871a2392087c63d021e39f44ae8e7d071a04ec2224089913e0f1445f80d5011127d6a5a83550f2a2934387908f049656cc045413b81f604ea308c61103cd27ce4f68dfe937f37c42d58dfe915f1e4c2e488af100909760f3926f29e603dc07986f70336090c043825c8597588416549b99d7a1a1a17fc72705fd26be1cf89b884cf3bfc13343fb96460fea0bac50f02e923762d188dc929318344df4821881e2082377c0cf0ddd0d963148364902f18a44d74769826e353232dc1c101e90d5e1928356829f053c3b444a9838212a20dac1c103691136209844c8b870fcc4a44513804e170a01ac20b102d00a601a8028818304f40608512867f5c2419f95b8855b196c97182ad1d81196e972865b262525964b281fe93e30c4c6ee49dd8702110a4dec8070b9253b2260c3a1098126e621787951f8d208620e84191acd19fe09b95ad1abd15be0a281848ab7026ca76419d833a26f2264c50f13c10cee4758829067507ee38b85cf2dfe17b42f1867f2e6e1d4a0d3c3a1034e07ea19dc33b1bf112ee10b80e8895b068cac543b98b9e18741048639034a14742cc94df09921efc256858a86cf173c0b6861f2976156c3bd930883f315bc0b181f884c70ed4131421b883e0d9c819821b03360ee4121421b885a15bc11a815f005a17b44ee410f89763b1c07d85e30bde06840cd811d021e086c01145b78626104c2db434b83462082068c0d102690c5e259902685e748e44ca89c302860bcc17883cf05020d1a11fc16b0806081c18b8427047e0d2a1c9c8e9270e3bec6e341f5872607d24cecd0f0b4a34424c5c7e118e902e605c8c21190525d6b0a875292471de449140d783d253ca063c7bb085e415420080d7018e4bc444540c788020a5c06b80c70dde0b2415a898b004503d63f280f5036a0c941ab93db17dd12be3f28bb881eb03d41928357095e0c944ba8356895f10bc38b881b1f761e440458752853b3bec6ee40f5864a0d5c9ed89e4818f0a7407a84af018e02ba4c5c0f913151c16a2d928484cf1884382826692eb4f6c4724323864625d24aec1b5132d256e0da89ee92471df411780e891ff09c414748d9891a4d42453d5f1124646f211fd4a7047d095604b82548da31b443db41d3838a074a3edd4cd04d51bbe14b84012e9915de33386630f49158647f8b2486af59843f28bef00c204dc46f89e50fca32cc1ab85ad0832) (ReplayFast.packedGroup 6 0x2945a5409384f6173c049816d0241024e049819d0646048602c8d7f012709ec2e7819d012604840b6c5e10c9e17b428583668243067413d809310b63af43f187dd174d024e02c85cf02da187c207820507e60c9419381a701da0bf43ee825b1e3604541c0883510722164430832d05ce024c6a187b90f6e1bb4a5681790ef6391438380b1024206540f28220865b016442c83810b9e05b430f83450f721edcabf877b0f2206cc38787631a121bb40bc8dd70162403c9ca432780b207e418ac7e3174509ee0ce827b062a174475e885b020e1f746c48d73120e169c8d243239d7a1f8c3ee8d94862b01646bf819d10b609ea182c2fd01da466a13dc19d04f60c14186c5d10fc61f743278ba1174e142c0838937172618fc10b8b8e860b016413d819d05df1f745d242dd840a0fcc18983c31ec909ee02c8ebd17310676b34829d04f617442f0864f0bda1894285836716f606746fe87731aba37e46c88d0c833b142c31f82dd0c3610149ba815303390b760838b43195e32c465a88b1042d06765bd8d5d1bfa37e428d8205033a456214ed493027506d602c80ed1afd06763068773118a2494769853d096e1bf2049c405036a173c0b6819d0126176a13dd66904f63af4b7e8e0284f70164052805916fe2e8c68587d91749096e17e840d1ea63c6a10bc4590b4e46d210ac0591afd07e602c80a4834f01645cc417990b20c9a0b9c0591ca504ee02c8e00826f0eb412787ed2d0e2bc2087c6b703f101e614b84270732050c14b842707324f2c13d807902aa0b12044c4ef0111024e04981a681eb096462840b38f2a0f92045c08b173e0c0c69b408b86120c145ac4061921a2ca41818bca80b302cc12d87e501ea02cc045949300b2043c10a830d00c218ec491817912b60eb40f889e724dd03d607a87bb0166022ca498059042a0c3419e8061124610b429a9055075a414416e40f581ea02cc045949300b2043c31e8215061a0cec030899b0a6a01bc0b988d106d204ea07ad493042d02ce19187e50776022ca498cb281171f9404594930659022ea4988e529260fbc059881b0e361e2c07a84f1053a022c09b429d8e2e1d4207ac0b310361e14b61810f2926109407a88a100de14ec14e87e513e50a76a49829d081102ce1f7949305de02cc09bc7e509f502ce21283ef01ea181c02c81371066168c5db844b01650bbe1f7949305de1f9446b42ef80b204dc21283ef01ea0eb405988b90c0e20cc2d188c903661eda059c059026e1f941f786e9270e23a441a80ed0832043ca49842501ea2284037853b0cb618a4102860710660bbc2d185a5133a2edc6e48a9905f21fd414a83f7016653bc3f483150a2510963f2949300b2367a1f7c10f292623d21f2c42b296a21047dd870f1f5a212a1ddc05912c201821c9c38911321fe4b6083e886f30e7c4e0437187060fba1b4c62707c9016602c8323a9262392177c6270a0216ac3204195832a1eda117d53b2b49085e0878b7a805b082420294470cc200b43ff41b58c3e562202cc059087e279202cd47f042e59a484a81d7136210fc087863d00de0bbc02c843f042e075c84a810f136201bc0da8c6f072637720dac43f042e075c08789b100de59a484a82ef0c4e03a431d85d906d208bc21287bb1dce2ecc5e58371036a0c8c1bc85a30976118430e96d707750f962d2832286d359a410b909503ae26c421f810f0c7a01bc17780591bba0f941b4839318dd0da65d785ad17950bbe08787e116762ca41c98b76842f10949ef8216853b10540cb8d871621085ea3f85b3136210fc087863d00de085cb29805918de12bc6ee8efb072620d47d38bca842f16cc31e8059021e26c403785b3087e130426e8cd50c0e085c27f829d0aea262c2738ddc842f1c6c1d985cf042e1684ad8878b13860bbc6ee42178e32085c3b787b285df3bec41b8879032e105418984250b421e141b4826105dd0a767768827270e0a7226ec96f09b913fe69b83711861137663783711c91130608789b100de16cc21f83250c0e0fcc27f84dd1956309c64684c1193113761f9860709ba146461d8cf50a0a35649bd8313054d146669886e9106a106410289f11bd513fe087863d296a041c26e86c7176e173c4e4851909fe47043e091be8b6f01a40db45b38fc210fc0878b9a8b5b0fc41019727052a4f0a2afd6690c05139e2d2855e887f524c21f44c1852a16da21fc4e7021e180c08787e516f61f9427389590982206cb61878517de371c21f8cb289831f9408784e70b6650ec0378bef1aba32cc2d684c08b67043c08387e509ce22c45f78d5d1b8e32cc1f98313070a104c169919a89cf18f4087856f09cd164e23b8c670cde210a2b7c81b0e2e1c6c3a9878b011614544f044e7876a13cc2738325076a4254490856f01ae0a3a2b7c1e70cf6197c3dc44f38f2641f2273c7e5137e043c6ae8b7b1966130646b8607106510263f28dc687df0f9cab843298db617fa087d493021d085626087e709cd043e3f2810f0659067ea0485bc828f0fbc4ae410f91ca043cb82819e821f043c46f8881028e067c4a88a5f28760bd42108409116a1f9410a8bef1b8e20bc6fe42158c0e2ee46478c7f196a328414a85b30b85067e0878592828f043c46f88810fca043c6ff943b028e043c279819f1bfe22d417a8409065222d417a83d1078a50ec3c985c918a2))) (q (ReplayFast.packedGroup 6 0x1646e2434b80b22faa1a2c05918310d0602c8bb0867f0164684433d80b2322a19dc0591a250ce602c8c56863b016462142bd80b2362a143c0591ac5094e02c8c068287016470b412b80b2391207fc0591b25038602c8d4281470e1c0c7840f05fa03b4095407187563b42012c7dd1c15008603880a3270a0cb41e380210e7e26bc9fc402180e2028c9c2832d01c225dcb1683c704da0b1ca04802112fa0e74a5286e1068203fc70d402180e20b1ca04938501c2009414b8977028604fc02c8977052e4e1403893b701460cb41fe840501c2009416382532812007cb1683c704da0a1401094a501fe52cc14382bd063a0ce42e58340867301c49c280a3065a0ff4222431d89f231a43ee8c4e857b47948f4848b23c50a1e71187dd1bdd050e2138143297202720a1d62d113a03fc08f8b84804b09b41cf802481c3028c4bb8517026209b41cf828e814701c49c2842714761c4449c80798dee3bd2038c079133e0e7c069897700e2521203cc97704da01e415e8287014604b47be407992ee028c9c28297084e0c7403c82c5007201140a180e11c2a263a03cc6e30dee000c03c431da70a25dc1368297084e0ce407c836b010e0c7444583e3278e551427243398146522c7be825105150cb614b95372775076629b848703b10c9e3ec8cba86471ef43df805286370facab194d0861b0c3418ac42f2c5d0c362d896fa85e70f14ae142ef80b231e46f68dc5048a397212ec61b1da905c609d80d18fc60bbc0cf82ef012601641778c6d00b20bbc725805902e20bbc068825d068a173c1798179061a049c0ca81151afd0c3602c83ed061a0c4c08a81191dee0a9c3c2881b19e50c3602c8d090dd602ec9dc876d03c90bce02c8345184a0fb4179830d1bae0c4c08a8119054e35e40938d28861b01641f684c908420654189811502320a9c67942f380b2332c65484c90842325c3348c8a84bb0bbc04a80591c96016428d825d02f2573c6ed425d8ee62edc2d1853882e303441778171033f0164728417184ba27aa068c05901a20bbc3ee8dc518f2398472e851b0ee614e42d38e3281a30c3417780d082c7016463640d180b2173c4e3855b02a6062418a80d12b6e0bcc1b2950681a3173c4e3817102c6156c04d819f03421a0406842f380b2338c1798cca862b016463b8c6505e7143c179430d85de12d40cfc0590b9e1f74719809b0ab65c2cb24819e85e7271c19f855a85df0bcc29886170bd62c8c3dd96f3061a59b421894f3121203a4797819b2a221b741f182ef080d0bce3f182f285df17444e3855b076a0bbc0cd927b03090c362e889c706ae156a179d6f32dc50bbe31a832f0ba20d2c4e3855b028a05c4043898c85cf18642a3401786b6005c00041f1805a01bc2e481f100b23804172c02d00de17240f8802d00de087415cc3b509e508fe02c904284430164a92421d80b240da0cecf031e2d05ae26d9620826f272c46e8137120a126499d4137894a59da032c065019301646b740a580b2389a032c05916fe2d6c17b8b6a80af00b403785c900ae0ecc40089d505ca316c1d78023020e0e2a02bc02d00de17240f88059005a01bc0328661080a172409b8793033a029412093bb0192015a09bc3b5005a01bc0328661052e101410e85c9100204dc06482b5100504de2e48807004651840fe847508f501961da802d00de01940b583bf026e0904b9083d12e4654c420285c929ba176c16441f18c621b520b5c02d00de19842e481070716015e1da802d00de201c400805703f904de02c80a5026d0196016806f0fe2041c016806f0cc20e2c40394610b92211c15c840526ea0194036816a833b01641778b7e82d71984016806f071626f20afc0591fe504de02c819d16fd01960b4815f11f500b602c80652dee00b41d6813703e20884adf93a10bc605ac216938f13ce1df405281430a2a1d620b5c059026e0194b7b82212dc256fcb488b5503e20eb4016823f02d6100ca7d80a529a60bca110c05900ca5bdc5cc41f1875a0c6c521413780ca5b84a2280c9026d01960f88ebd0ba21594032822104f70ed40f2865f2afe1b42110c06503e2174401683a104da0ce2032c1f1005a1e74032421b8f0e000210bc63509d907c602c8db7005a5b9c02c802d0276085c3ee821b03e208847298059014a2584669422180b202942b780591bda154c6a141f180b2086c052813b0fba085c01681f1024e3e846728ded05ce065c18994f91df61e1441b8879076a0d8c3db82610dc2489210dc05902761f8c3ee802d174a15bc5d1421780b200b409d87dd0fc6085c05280591d21085e02c8ba32d862e920f2c3b50f71048e9c2826d11da050a016d49303ca048c01687dd2dee367a0f2c1231d7a5bdc0168dba8247016401680930246069a075c0590245024e02c8db6805b024c1df80591afe01640f2802d206d025602c8e46805b01640d381e501260c943dd821b205653cc937863b086203a40c480eb205e1c1c48497030f0a00b4723805905fa10343b98205052a52c404a887b1bad081602c8d2e83cb016404986951c01067602c8314832b01646ed4121a6fe145a049c19d012604840ca85d11d7a178432781070bda142c1b3863f03ca1f7466d8cc7120e085c66641e58bc217b41b38ebd06190656049817980b2334a090c093033a048475e816d8fc61f74673412180b2) (q (ReplayFast.packedGroup 6 0x4934284924881970fb46e88387081632fc5a28cc319220bf421c8893112a216446288250dda25240ed8c811936054c3ad886329420eac6fa407b8fc601ec74e85c500de2c8c6e8890926fe099c3c2859f1b724e8c329407b87da3a742e2806f19822c8c6e8818f070e3af430d8207081610d431987bb0aca1e6449381b9106e209443c82b5030a052c4a2850b08ee041c2d189e90eb63c640ee878b02a601f43e983c52d4e13542ff94410a4e1ec406583ab00f60c3613083630626352417e8b6e856b24f418693a301ba0a5c20282b488031f8c714419b8802066a1b5c7070ea5031e234974508cd02be2e381f6805f1bbc3dd842f20aa263c14b82ed018e10044d280af04de0dac01743f787da0fdc19d461d843a04ea1f8c0eb034d0c761f8835b07d60c721f8c3e707e20ce2307c1b502f118261d9835b0672573c25741b181d6024a056c0ad07c5047626e8303067d040e07b8639046606b408e883f026a025c08140f78c7203dc0d8422f845e0f8a25cd3d511450dd61d590671da212e49d48375244902a6054838a8ae3472c29ec53d0125156e075886906b5156643e847a8aaf155c2ad85590ae24412303d3fd27fd175e91481c323c5175639b9268896312c424b848b249d11be0c88193194d0ede23783b71ba9150e0c085432cd515ce98c872d26350e9601683a500dd139e2ea857284b32e6c3f184e68433096410c8c3c8bab114c025938c865f36e40ab832e89cf1f645c1441baaea192a208c3870712139a206c40d050e106c0a1440d8822103407f45bb84420cea271c3f30ee6056c27145718ab6122c88c455b8aae15642508489220d156625284a311b1155e4e7960d094e12449a344518bca5722211c423108a155c228452da46214b486a454b9cfe16b2296c1c323d5146691781c323d112c692f925d09024952237c3b7031e3322227c3311b7111160ea922c838f274c0e381c303a248b20e3d0d1038e42da211c845084612642409106884743ec2469328883f356ca8a8abc883b1464143841907650a662f388c0818b1864599908f0bde5aaa057c299018a02bc25886fa874711dc63386bb15790cbe6dc815b18e90b9e2eb85d5054107ae28e85250305068616982da83370eacb584185971a35c417e8df682df04c493741698fc60a7206bc3ab0f6d0306b34841d01821c9c173863b086253cc47380d7288e066c0b4816f2cd205c20b7c41f023a5ad20b4d26f01e6152c060863b086207ac06b8e7d205624849c540c185ce0304b3489c724de03cc2a588e702de05a40b840c18e4e0b9c0608c5b1335030620e842307461c9c173841d08460cbc11881d71cce0f2404d89c70ab605140d08445030a1a040604445809616f220ec727088a0b9e173832f8fc6524c6f842e781360cbcb3f966d076a17444e3898305ce50042de9409051a11bca4b87b4857f57b44564267adee18cc2188687288e099a107c62d1e36244c41a807d105214b40ff41d98b52181a054cc2f02ae02a410281d9191a083c15f86172d8e351420e862f2cc634f40c89506857f30bc10280a903b2083c0ab83250382060469b861f23cd083e2d185c50b9618a469e41d9985e076410785a30b8a172c64480e7190d083e0ec8c81185e055c19281c12d2e193c59e850b01ca02e48979149030216bcb318c8883b30c940e081d90b96185cb3796632d2e193c2f6850b00de064410780df0ab252cc15f420f81ca30bc91691330b5e3a3459a41d9985e0c940e081811a56055c30795ad104e20ac9c388cf104a231c30e844f164616ec8f385c50c12083c31681910a3607642b8420f864a524c1cf8d110712083a304cd23103e34722ddc5b51a31113e0e08d050b6a479c2e281b90b76341a054c2050152168c22796971276189a227c6352cde524c31a80a90c1201bc52f844f0c4f34dc30fc5b51a41113e19281c10302168c6178157163e039422785b50c3e343a227cd17089e2d4a30ec77306260e1484246098b5216bc68d40a9985e182430e80a90c4e524c686462981ce34da313c5cb02ae0e248ef892f0f5a47b43b9861f8fba34e230ec609064a07040c085cb040918266178157064a07048f38181127602a619294930676101c0548220829f053c2ff42db831e0b6a303c38902b63c622ecc0b50d8516ce08090b7039e472a2d8c191032632aa2d6cf0f1cea070c79f42b1870a0c4c3b98f8a8247048c3c7870c828f18340a341a3832a094c1c2809281b7068c15880fd01b5169634c875a805f10041f18ae3005e033c2d245ab8e5e1cd439c874b26e116961e3940c8aeb52a414745538f161de43d8420f8382083c83845478c5a064436b405980b23fea29ec05918e5007e02c801e830f01640c3453980b23f3a29bc0592a2514d602c89cc8a3301647d0450980b21422289c0591bc9141602c8bbc8a0301645e444ff80b233ca27dc059192d13e602c8bd689e7016471b44ef80b2395a276c0591aad139e02c8d9a89cb01646eb44dd80b23732260c0591bd912ee02c8cd8896f016460644b580b23782257c0591c1111d602c8d84887f016472e442580b234ea204c05919b90fbe02c8e3c87cb016473043c380b2332a1dfc05919510eee02c8c9c8767016465c43af80b22fd21ccc0591bf50e2e02c8d0086d301645f2436780b236fa1b2c0591b810d6e02c8da486af) (ReplayFast.packedGroup 6 0x1ea25dc50300f5126624c807a892f125c03d407f80fe01ea251c4a300f5129e2d7807a894b169c03d4493892601ea248c49100f5123e247807a891b123403d448b891601ea244c48900f5121e243807a890b121403d4483890601ea240c48100f51286253807a892b129403d43e7894201ea1c9c3e7072510ee30586aa88274ff421d44119ffe156a16ec41505b90e96207950687471eec12c40cd819a0e9215fd621057d0d2e00d83a281a310d406842e5821a0b92044ca23011107c608681f08617163c18542d388260b4a153c3f9054d0c8e1f389a285eb0fcc47942db8c1a170a132c32304c90ae630d94d9007a4e7a112d591026d006e112801a833b125403d401b916a297c26282db05721e4c000859f034e16ac31b801b2dfe0d5417a81070c1e0f141a5819d0eca4fc49f98963231d067620893752316188400f819d0776056c25d434b877e04741a5441183020ad48c542dbae0a0b6a1b4c41106d10b6e15c943b0baa297c1df859f0a0a16ac1dd838905b6131452f85ab07760c4c45a842109760f0c271807a8bab085416d859f0b561314a1d8421003e024c2dec17503290b6e4d8813b14be16ac10a82b905b60e2c19e850102ea50ec19f42db857208541f685bd14be01642d588b504a6024c18982f705b612ec3b9815b134516f6a1d81948b570eac2d545b5870e04ea2d9d60106e116ae40282250f261ec4262801b11a908962e287450f26222411293ad108d167e4d8813a8aeb16d403d4573898a19dc32545238f1a148a262c169033d005e00b87888837172c32286432c110d7636f85fe844b18c420d4083810601ea10dc01f0436142c60487d906b9086e327861b2d7615cc1ae83532c9e007c06a84c50086075c297806f0372172c5dd807b06a6065c10d85771ab611ac1124573ada62fa2164c4050591155e2d587350ae61cd4399873d263914fe0308bf68a7b0dc4b1687588a1308640e28437244513d603493e32a2e06da0fbc98f05e106f60ff81bd003d05360a4814d03a707dc0e940ab8db212cc0558134810f021c328410b8032004c0854137826e01ea26ad5910ae912e627a807a895b12b43a485d4895b4914398924286ef0ddc03d44738d32515221dd4a92a9a0bb20abc35702ae10540c78f032a0d109e213843a86bf0be41af42198382086222cc15702b233f2228d4250ea9113630284b91f0611ca1b4c34b07060da2211c55700f510062d2846a81f7524c07d43d3913a01ea1cec3af0fba0d1207dc0fb24de59b430e40db873a036a1b8c42300f50c6e2de807a83434bd40cdc45900f505d6189840f07120f9c0d040cb81561fba052c23f05ea006c0aa82f280f7524c03d8df081471d0c39d928e80f71f8c0ba8509014a13545918dd1273a01ec62e83eb019610040cd801f070e028c2e585c500de0dc45c48d6b1c863872051c0a509aa05d403d84010a12028c0f3831b0756232218dc0a509aa05d403d84010a12028c6d584d5014a24243c2817514be01bc065807b0802066c00f8c5d0a122c8c9ce8dd10c2a26da0cdc0a5164618cc3dd8509086a17440cd80a3041210c448481e7046a24843c589b5095a0f8c4768406833702942e88509075a23240f380a2819701ec62e83eb014a13545918dd102ea032cb6d85cb0b8a1744717806f06e22ff2065d6cf014901ee26a80a51d7a05d4065807b2d9e2ff2065c4d5014a3af406541758fba38ac052966502ea13542008509014a2c8c9ce8dd10a225bcc1e98c5d07da066c5fd8509070e0c6c21c8d6b1c5a22443cc885f10ea1ac4661419b8c661714228853e82eb1f7471580a508025bcc29e85090c660f4c591883118ba0fb46e8817517a235ac12283711a92066c6b64175814a2c8c6e8840107a60fb462e853d0c6620c4b7982f702ea2f1468d824506e233e468e819b8b8a24fa0bac0a507a63174101850916464e746e883ed0c6620c4b79861102ea007c1c385b30b461714651859f198638b43168ef912d63b5c2268dad02a60c440cd45b3814a2c8c6e886331062142432484510c0214fc2cf8e2d198626a42258dac8b3f0dc4712453f8f2622cc2cd453d814a144471440cb8196007a284c7dd1c56029449e840089ab1f7471544b192422c34147816f0eb5107e1cf853e877b1714455437183260e1c4d640cb8c36032cb63434188ee19bc3368340817302e44c88b4686835004008801312d9074e0e3801e820304040e985b2861b17bc32542b58a7a0d041b4815d096d0896258822484cf47348e991d523a214248c44225a4be49442429258823b067408e96c3043904760d8838907ce067408687dd023a1e64037880902e504760d8819d086a0874b7f812710361894390811c833b03ac04981b5081e04341f38389030a0fa43cc889100de4e1c0ce82252876063c0ca418585fa0852051cc5d198225145c38e1b16463744a3e8827105235a49c3889305fa028c78d8371003e01bc4508daa81971f8c4dc8ebd0c362c8c2e28ca30372032cb4a89431c721c041de40cb96463af44dc85c50372328c6e883870802032c91287ab0f5a2af491a874f0665032e200814b0c665bfc2e2806f16463af44dc81b91946172c2d183ed1ba20e1c30d840b01961e644938f19106e054c3ad882510f2077420f810700fa06143d583ab0fa60f14b5384df061a0a2a0c2d193248e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac655e83151fdd165e0c985e48aab00ac2aa84618cc6118400893fe88a7147431884e708a6198c230801127fe16642cb87a327e11aae865849721a51a86859848b215d1a7e8f291e9092a42aa34ad0c9253a126494c468789324aaa33fd25f0932495233dc19b254d0b8630d82e08cef11dc335c66314de11aa2b0c50d117e03542b046518636557c3284661a67a4cb424890fe8cbf545463387d68cb751b404246518ca2196c24784932235196e88484a126a5194688f936b09224d5a056c0ad0bfd18ae8a29147091a426a2b7c493219d130686b92bd09264b52230c66508c212ca13dc27b219d116622c8c2e88bb07040c085512bda1a342328663098218ac2b7845d065d15be25c95670ade070c249873b26be4d24a0292608c5713042a8845d065e12e496244c188ca1a74af684c10d1a43543e090d88c4b434424790cc8983119433286630cce119c00380092bda070415a8181010607440028511065e4ffc259862509261302312d2cb0c86191428c8f911f1e01722b7c1d10942128c9074221a1a608848684547ac421a3409f441f8ade107c95584812571107e24b848b25490e6694d9299090a4a821cac4af03360e62068c01b02e102ce09d801b072a1314526909506aa5b0c31280b301a211dc0d3810701b6183c8d081a5234e122c0bc891304290e561ca96c309890e563e28407212a058c328813b00b21854262943b072a18ac41588c7149a151c20494b50f2a2524387841f199d151eb52859c872b01641dd83650a8e0e541b34651816613121cac39f13c502ce1ca80b28bcb129c04181dc8bbb21242d9d4e108450e16a2087b086d30da41c283ae8a7b14f45e1456fa56a4a9c24292c48ac3186432682990c9e423c439804b0c2114863e284079816101c1298521062a1e1449e801f1646006c2d9850d0bba5ba4b3285a30ade15822eec01f0c325b1c29086f3062916cea31801e8adf1f8c5f98be71772351c5f8456197da2efc6098d47181d1486319801f1666006c0378b230a42255c5dd45218ac2006c59181b928e9101e2908c0a85ff0bfc5cd887f17ed08be1048407045d148629082528abb10c40b4819f03ce1d5c287866713d11486218863b046a49bc00d801f0c322c8cb6380e91e923b3cb1786b30a4114fe873848725f913de248848321c5020627b8081090a126c981453d975602d459045218f561b82260c6cd2571109e1e29522870b0da426e838506b51046083860f23350e5e1cb826d084d0dae290855c86771f7426042d38fa21d5c3c587628347065404981a306260fcc169433985fa0572183c11d02f103860a1830301c10a9e11f83b280c314fc0308b21060e2f0a110c49b2195061640783c527cd048e0918185093a12848db4185a36a127c8e14123923a198c9ff81232386124c8dc4123892212848dd411fa78e11aa07ed66901b7036c0c2813a81b7036c09d83090606067c2b787dd0246038206dc10d07e207c406d822100de047c1d9833906b613743168efb0626105441a883b105224cc2088399098a15bc15380fd02860cec3e486f906d5047e086822100de036c1f8811f0612067c2b787dd0a7915be086856e8a7b08fc1ab84c1076a4e9c77b4221823e006c09d83090606067c29e822103ca0ed43bd87770bca04e229ec10d07e207c4209c7dd05dd0dfe016806e8603138429e40a7814e194213dd2c5093e4a9a121c28f052252a4b0083d2842f0a3c14881f9a95216ca0d2d1a10926469a0afd2b1257e121496b411f8ba204341f88093021a17442e4806f005a173c2d1809501ce058a06dc11f0ba2036c04c81a5023e18d40af8b1f2b22169c5c08466835f119c2d341a5823e036c0d2859e81b70ed408f80db0ba217740fe40cb8c2e1474b4680cb0bfd057e086811f06fe1864b42411f81b6057cb34811e82bf59a406d810d00ca0ed40af90950e3e079a0afc15f05fa04ea0afc0db050e05763ee80fe823f057c0cf8301050d036e06d81f901b6085c04c8ecb021a17441da8965023e06bc28b40db81b610b4b9082172cfe026449e85d1076a23fc16640fd82861e1c26e40db92c2057434f80db076a03f4087c995059903f61da80db0d3e0434037896102ba10b407e827b052e1e6c2098243021e005c2bb865284f7036c08683f10d3e25840ae827a8ca711ac2d3415d81b60572118d0b70ada43320aec10d0d3e01bc01685cf085a08c4329966907e20ed40ae81ef812606541c1813a82bb43240f791df012a024c0ae81628ca70ed403e82912c02194c95584872571194e249849f2549194626784b28c83232c234463d8cc611ea31bc5c90cd5158e01883610ac518a6ac88be30279189e92f874124cd18863ec8cac8c3f44549b18493269518462e596a88c17432494f81cb244918160cd8cce8bcf186c016968900dd16be3dc87b70b5e1d622f2c2410f6d0cce19992348bab10fc3ee84ae8b871c4438a824b0f5d016eac0805b11f116be3af887080b71ae402d4329a9e603a4484926f06160ca22d5c8472d11169e2d392b92596120c95545a78b4e123c24d92a48b4f4adc24292a88b3f5a242c7c5e5108e597c3ba455b8c6216642f2864a8a0b185c79845038916121499b430d8bce0c3227bd2ff260a120c9884081a5fa123c97d407b810201ea24ec49d00f5127e24f807a8937126c03d44e389ee) (ReplayFast.packedGroup 6 0x42e052810b07a504ae1cf837904ea1b643bb83950fba0382085c51102c601c4a4980a50a1e0afca0480ab2e160e7c00f86d51f72042c2d185c102761f741ab81e307c9042e28787532abe007cb2b84e1057e002c09a81c714b61bfc31c851d11f9041615f80d302ee01e423440e7814a143c1c083d30157502414840a5a9c2039c14780e729c20ec472d9067073e1d4c145891104a2137c052801b12f502963a986e30006137c02486f10a22143c00f94e1020a03ec9e582f10f4e07dc1e780ab29563b14337810b2bc6058c09d80a50fba055c36a410b8f0626643d796ed0b4657f40a986010126042c2578ccf096a3c0c1fa410b82161b52082c6e30006137c02486f10a22143c00f813529562f8c76280ab0cde041434080f30c721e840d686a5113617041e786012dda054c36a85d500b2042e1f982b0820b10cc08582ba81cf1444098813301ce0ff418f844281cf5644b2f8ea90ab2538409d897102b9038621f819b0255015eb7b8056811f4254b29861c805b058c32b81b0803b4ddc338400d87e2024c09d8095001e007401687dd068a056c3b980e1034e00341cf840d0672023c1c98311119a238c4a4806e81c3003c09d833b001e007409d80e70a6a025418983f3034e1834122877302c61f74203815b05620c8c37180e10eb625e428a40e7867614d40d38313011f0ce43ee843f080e1dcc0ad8322803b04ec00e83f1034e07c40078412803b0fc400785d5003a01661ab87dd06b500760d381f102c6274400e806e805b0fc40d3800f005a01bc02c82a7001e04ec08e87dd05de274460540598276069c0f880e6805b0164016808f01cf003c11f81a7001e0474082408f801e0d6c25783b302860ebc40f8835118a252202cc13b001e01643ee835680b3003c0b187dd087e007625280e6801f016400e81a70036003c04780fd0ba6051c3ca84e8828f14e44af408f8036023c2e996690036007404785d306fe058c00783f100b201bc05981a1028e039c0eb4147895e0d9c08c84b4811f003c00e83f100b2006c037808f028e0dfc5db81630342075c08c80e70969075e00e83f10125068666780e70775051e007801d07e2006c03781a704a6047466783bb0c1a1dcc744815b07262332047c059003a069c007808f2d86041c30791b2811f016400d801d00de003c047835b095e0ecc26e862d0c1200b450783ae811f016400d801d00de003c0bc8195032e4904b3481b880b3006c00e806f034e003c2d1822f094a333c25b80fd176e12d41f88367023259a4257401d80361f1400e81f50a1e0164b19808f0b4608bc1158406811f006c0eb81f50a1e0af400e80592c6617ec047813b028e026c15a408f803a01642fd813b03d20ad400d81d703ea143c15e801d00b258cc0d08717085e2714b7f85ed2bf6023c1e942bd88ee54544ba41e9857a007402c82b503ea143cb1981e908f20f4a0d0c095040a085427982f70341051e21b81470da6121c86342bd803a01642fd813b253e10dc94642b5803a07d428780592c6617ec00d800f07f6174c29c81b92482492c9298437072908be2ba84a709dd08ae04d84d5063507d63ad822b003a245405981f507f508ae02c801d0453154c0ecc9e10eb200cc586844880b30eac00ec2292cce04ec04a801b045200740eb80590742026c12141478e524bda02cc147084a144c1b2838313be01620a3c51b094a277c10284f30126066c21d40598a260d941f78313130e051a00ec1d70452599c1fb801b001e007421582530f2a5b0ca5a87070276025402c860d03b20cf420483bb09f60bdc2d4838902b625243b982951186177c1cf82e283b3024c0ec859c803b094c114966703ae006c007822f083a08ac00e83b3095e0d6c26e8817141d08ae1158092845f006c78284c9103657b463385d30b4d08ae11585bd067a10241df8295199e16a416d422b857a11d40ec84fa8453006c007822b2cd20ad40c083b1045108ae00d800f016605c429c81b905e6094a114c22b0a7206e44ee91ce83af049c11781d7003651fc11483690ba6112a114c317001e006c093822f04a651fc10a81d7083a14e41aa835d045204ea1aec253024e14e420483bf06ea0eec4a488230b0108a66cc816307da205c1149387112210e439181a286ab51fc1178253024e006c00781d70a72333c2578475096a05d41ba8366862f003c0eb812728fe08bc129801b0a72007410a83750a6e15d4667817509690bce0c08570845f08bcb34801b05a205c2117c1d701a636a404d85e3026a08bc3ea87cf05e61e2c3c88154845f58e442441d786aa45542f18da90165003e007860303ae003c0d383f103e202cc31d84310f7625840f38909136a40bc03c822e801f03ec48494f3292a003c4248520801f49bc079890929e60c2c074870f0c7608243dd83170382006c007890929e611fc07d863b03ce0d542588a5b125e06ba18bc55d062d0ca63b482f70715075e2af855d03ae18ec10487bb0c460ca2056c0ad06b90bee30d83d5079a0bec9ba46d9a1da4c7c24993208daf438c872848521d11b5619d84dc8da3123c94746cf8c3255ca366d5790d8f4ab4969848525751b0e36186c726ae12049b046c7892e12149a446c3a67e4cac2459334897712ec2718e388d73172c3dc46b7a14246bc24391b08ac71ad42b1453f8a7e4c0a359c58b18cd)) (q (ReplayFast.packedGroup 6 0xf2402d4035805a24f409d802d127a01c40d38065006a0fc40f88163024e065410281ef12950196038802d127a088c01a8065034e1f1409d811d080d019649e8071034e1c5c1c688090b42110c12981630a7201bc3c283810362129c173405ba72a07ea01ad6c3005b01c4016850b0c6600d430d852f0bce3a7402d8b7b16ca2c8c5c8801f04462dd40c7806502ea2dc477f89d7172a066c9134065840e1eec0dc85890afe1f3c3e9961b1b69016e0168b23005a142c03880350bce007c11181070c662684b37806f037218fc0c89227231e03b4441819b1ae900d60468071006a0194016850b003e18cc5bd8b37081e0fac02d88351052530cb378b9480b7249c02d408d80e2088c01a8065005a142c00f8107010602344588df918a2427c05b809392064492046c02d0a16019400f80710446041c182840f1aea30d47ff8827270e249c0494065806a01c400d806f0c5a00b433980650446041c28584f1011a103c0528c611aea0fac07682fd04b625341c0807d01561ada052c02d0a1600d40328071003601bc04686730446041c0528c351ffe209c9c38efb1646354a052c40f0c5a142c27880ed05fa253403e83ed0d6e096c1c080aa811b35746fc8c511e3616e441a4065806a01c45bd802d0c6601943838a2100e22dd401686330f9e1f54038850b07a22e440468785005a01c40a5801b0f1601bc0aa8ef710aa2dc2046c03500e22dec5b28071166e01c42238b5680cb00b45918071005a142c59b80351722019407280a503da453a032c07116ca00b4038850b17222dec5ba801b00de18b408a81971df62dc41d288350752054c41486130721016e00d8b96806b59a400d802d1d5a1bcc016850b003e01c40378191094e088c01a80df245900d6016850b0ce606bc01684cb0e1e142c111807101660234032801f006a02ec03740358c2e3ab426586330f7614741ac85bf006a195402d84b308a600243c0817c817702ec05984f1010606440648227107220dc40c8825024a17944a98381049103260c880bb016600b426580ed186a51f405b882b03da209412483810bc902ee059802d09961c1c2858c611aea1064076835f130102cea3f8071005a142c2658b37143a07b2052c0bb16ad024e00d806e80cb185c2e696c6805b01c40168093014a034403240a580e21454052802d01260ffc6e18293034e06d407580c92cf602ca064c1a701fa03ac08540b38ed213b400d82dd00dd02960498071019200b2049c071034e00b407e80a528fe024a052c1a701fa04aa016c071034e03ac00787c509e2029421a840f01c2058c059831d005a101c0d3801b0b9e01bc08c820f0702096a08cc769023213b2070c0a5086a01c40d382e5025e03b4070412f80e2088c83040a5814a599c09d40a580e2069c2788163027651fc0da80a481c3038427c412b82760bf408e84f88217094cb6981a281c3047414340d1a6fe1452064c1a72cce0322049c071034e13c40b1809329260322049c1b50bb213fc9f680930a0102962ec82048127020c489407180e2143c288949301c2042c111809308ae0294059801b01a20af4082410b8a22524c30e8511292604ec287851129260384059810b02c601c40a38143025604bc223833e828f14440bc949301c201c44f541438a1e034400f83870a2203840b1810b292602cc00d800f1f7201c41fb877f02860844415882507561ee43d885a30f22076c45281e7030d050e288800f0efe143c06880e1292602cc038801b057a054c1d5923902f6079c23481048127143c28880e102c6524c111814306a6105430e800f0036034440b85390372007ca839227130a054ca0480930efe0d32068c0e12926144406841438a2203840b194930a1e01c4052810b01660cfc26e84ed088e1392052d49301490386a498511027614440708143021608520a1c7dd0a2205ca070c7dd29261444287807101c205cc10284f301260bdc3758f71252219a43a794b50329038677f89d7001e03842dd82f7250d04be1e1808f09c904ae27d808f09d9042e288800f0e2e042c1cb97170dce02cc09782788217143c085829f0a2203ec0388717085e003caab87d5057a1d4c2f685e32c261c0c2e786990209042e21787172d3a181c4e28511001e240409880fb2aae098c29c81b9216e48bc249922881a3003c29d80d081a70a5c41e82ec80e3524c038874f0a1e1444085809b2e162124168940929c21af418d85cf0b92003c06981350cba05c414d82c881a70b440698170821701c43a78511014a003c00d87170e1e1c4caf1824b0166042c0f3816f0979042e29c81b906650296288861c813f575402c40718a220294038813300f2143c04b84690e4e0a8c098812b021a042c94492b9228a4af48d082d9013e080493f828124e104ae17882810309042e0958485250e4abc085919e82574b548d3928f02170b6410a4105837214e4074d22901cf48bc242922680e3524c052850f0a2201c4073800f003652d4074812705a610743a983cf078a0f4437b86f1125606cc18d946b0b9e05541b485390d8a024c0ca8261003e0fcc189836310ee21b4082890f02c63ee42264105848e09fcaee833481cf01c4a4980a50a22143c07387530dc61bdc378810b020a04ac36a805907e60c4c0a195e30ba9050e30687730dfa0bd4494824710de5c2c19b815b003d) (q (ReplayFast.packedGroup 6 0x3402d802104de09b440a969500ae1014155861b01124dd4006863127e202a2044c00d0b8a016e006937d001a00840438089055609b4b4a8057037225e4138826f080a0a5c2ed808f012e24ac02d4097801a09b449e827105060b32047c26f052e025c2938321011e54ac0a8409784e2055401cc0390271023e29383210ed6385417487530f5a3f0a044c00d12f224f4138826f04da2054b4a8057080a0a5c30d82070f4a15dc33a87bd0ece52a41f182e90ea61d64371809d0ca2190c10f80a704c9021e006937d004209c41368097010e02cc04f87a50cea15dc20280dd011e02241408e98813f0034202861b040e1eec319814f11150226006969500ae037400f826f0bb60aac13681b904e2101430d808904fe1ea4766805b08da059c1b5408f801a008413780dd012e2054b4a8057080a0a5c04794a9013a027c1b840b3801a186c2f7809f0c99025e4d0800c810f025c043800d0b8a18c4010826f04da5a5402b84050556186c2ed85252b0e166a04bc00d062a0084137826d102a5a3cb4a8057055601bc0dc809d26fe007c04b809f801a5a54090406781060962010c0670042027a054c1eb0b35027e202829726fe24ac00689a10f4e0c6a033c00d00425a5402b84050c36019c9bf821f26ea03642e58183051e1eac3d6891105164e0c16081390a2d019e0068297013e019c2e280210f4e0dc204bc259012a025c04181912179025e25d825880cf00342e58405011e012c06e888c8043003440a80172d2a015c202861b013a4dd40068013102a5a5402b84aa802f00342029695052e0aac30d821f2aa60bb4217800d01520aacb4a84050c36087caa982f101664dfc0108ecd050a005a010c00d0a3e259c3274017801a101430d821f01b25a5402b80a90042025c04e8067021e01bc9e48016816701b4ab540a9801a008404b969500ae18c404f803d03d61664b2f859a813f0034202969e812f0034b4a8057080a0aac30d8ec3285502560b683271979024625d80b31721023e00685cb0595022605d80c8810f4df4006405ba7ca0c6a02cc6bb00a74ffc0368916806714fc01984f725f5003600684c4806714fc27b849d21c9003614e821d00660e7c00681a700e2278c0fa4033853a10d400681a700b601c402c861d003612a43ac8033010e014c2d280890f961f3432f8104811300340d3805b053a10d430e8071006612a404380530b4a02240aa808f06d207d41258059003614e43ac87c5080e27843d785a32a2a0dc403e81dd104a225410282a50429021e00681a700e2022402d829d086a187401981f50952092c04a808f06d2016400d81b90a721d643e2840713c21eec3c587af28d64e0ca8a83c7079e0f5ca6785e30bde027c210892b06e2024404b8285010d027e2d1800d034e589404f81630c2a488c1508328813f0354b8988f6812b07643c587b0811f0eac1144089801a069c038875a80b7026c02d85c90111016e038809b1092016cb85408980e2177202dc5b30b9e07e202cc095001a069c0b4819f00e21d6402c877f00b61704044808f01f60eac2c187b0812b016c02c800d034e02540b182a9019a174a04ac095001a069c02c816102d2067c0388629083e0234200409584a6023c02c9661012a16d40ca409580b600340d383f900b205a40cf96610b460224038839d012a077c0ac807d0d3e0eac34a8ef129fd016e02d83ab00b1016e02c800d034e05a40cf8071011e03ec12a805b27c2108c04893af27e6198c45d865280b700340d380590512095c0b4819f00e2016a044c00d034e023c02c8169033e10c407d8757114a079a02cc00d034e05a40cf8071011e0164044813d027e0a3c4bf82908113016400681a7011203dc0b4819f292601c4047809b012e0da4950929d07ce125c245929f25324a6c2e096a908a1016600681a7011218e40478169033e036ca498381076a02a403e80590466040c0c48163013e0e7202cc00d034e05a40cf8089011e02a404b828501b601c407d80f3025a1a941e283d105861d6c3929615113e0162054c071027a04fc180875a811300340d38169033e524c038808f011203841b480a881c3022400681a72926026c0b88549048502a6950929d092a122c864959125350226070800d034e05a40cf80710c52107c046846b08d2022402c84e10eb5016600681a7011e058c30a820302d2067ca49831d076a036c03880fb027e0a144a380a900b20a1c26e835b052a4fd41d74059840600340d3949301f6023c02c87dd0daa19a407f408d812e0232070c663001a069c0478169033e036c03880fb0e49036e03880fb0036079c4848629096216943d585a6815302a4280400da92604ec00680db098a0434301821c81b70034129813b060e1312006c4c5021a00342e783b503ca1edcad8876d0efe07c40b1831d01b61b8c30a87c3125a1fdca39815303fe0264b2f85a708d2136402d40db898a043400685cf076a56c4262810d001a173c1da957f0272036c20884c503ce023c2e784c5076a55fc3db810d0eb61d4c28a83b9271103460c986210b61032685b81cd0c1500869bf8020817701f430581c9088902de041894c816b146c2d48506816712e425d8b9a814b571c9ff408d808e04fa032cc172a55016e01985ae806b254c69280b518c100b620a8f06801f00b449e800f00e214540328035110e) (ReplayFast.packedGroup 6 0x81409881db026203dc22f420580e20bc46c041ff8232037400480070966013c10041e98cc6023c23241ad855e34c2099c0710359011639b80448007000c08c81ff0266076a001c1ff0266000c06e81db844207a424f84a1255106b60938e028007000c053866d030606b40828476835b04cc0ff83d2819f1f747014045835a198424181da8007000c2fc85f703fe04cc07283d32bfa11dca00866f002604bc294400381ca08040018071040a033c0228f731ed61d0cb8e4205825e0804103820b019a05fc10081ff026603dc0fa83d2840317fc02180e483ff03dc48e96212812011c27086650206029c10081190a8207fc2ff8043879a010a0ffc20707960f740ff89a6840303dc100813303ce04cc07b82010407434c965849125710806b1081390bf907fe162831883f703dc087819e83f3023c07641f7a5a64b1c24592ba83eb152c00f41ab9cda09dc01e842903560e3a0f8c1f103ea125c240935883eb4cbc245934081870064061819683c3078490741f3a17a42e424b90c083e34d94281934c80e70824092823500e62f8c216956d2bf907be2ba819b25d60b5c99e41ed81be51220f4c1e90441027e04f92ff2622127487441eb81be074a0f4d2cb093a4aaa0f3c6250942124c95b41e3873e296a0f0d203090a47f20efc1dd012e17f20eec4650d1a119c331823b0845073608e81031231026e04d81cc83b7121c88e41ada6aa198424e910a8347564c0ff4099823a042c0df81ad0132042c23484670c7a068a0d7c1af027506b61da810b035a1edc2ca85a6837f0364072419da33e469424d91a6813706741f3809a833b06fc244819d265106fe0df933283b30764241849b240d0766900848f23f506fe241934681370734247849b264900de085809b033e0ed401b419f81360c6ca0496be829b276c0df8467029a067a0ebc11d0a8907360e69331264e122c99d41cd839a4d14242935c839b120424b93508347068c28e81e1033d0036367800c83771ae400641b58d620032057c0af001906ce2b0800c8363184400641af8b1e00320d6c59f0019069e2ad800c83475b2400641a18b5600320cfc5050019032e065800c832f0ae4006419589ea00320c4c3bd0019061e20d800c817f02fc0064185a32e00320c1c30d0019031e063800c8303139c006417d8a8600320bdc34b001905e6b32800c82ef5aec00640c5818a00320bac299001905ce12e800c82e318fc006416f8bc200320b6c4c3001905a6a99800c82cf2af4006416588b600320b1c64900190586b17800c82bb24f4006415986fa00320abcb2300190556756800c82a728c400641519d9600320a7c6e50019052e0f6800c828f2c7c0064145985600320a1d64b001904f6a7b800c827722240064139acc60032097d66f001904b6b63800c82575a0c0064127845a0032092d59500190486a6c800c823b18c400641198c86003208ac5bf0019043e2e6800c8217171c00641058b8a0032081c617001903fe319800c81fb18d400640f78a1a0032079c50b001903b6327800c81d7193400640e58c960032070c64700190376322800c81b7186c00640d98c320032066c5d1001903263178e4e8167121436940a98dae124c24f92fa813f027c97e849f21cd027e250849b21c5025ea5f800c811f172c006407580ea023c88b84972241023e24f849926cd021e331846a80eb4d0c88084952671018e2458493222d016e298800c80af4b4c8a584bf2555012600685f10bd2192c021c00d00920f7c2f8804300ae17442e5818100b6018c03a808702660b0c5998701003e0abc22c8f10810f0f54a4783a280eb00342e885cb0302171428585110d1a56440028f331e4a12147944063801a016c02b80430ba2172c0c0804907be0f54086948f00c6142c00f890305863c44043855080c706043dd86931e2208643f1832e80b700342e883d500b6018ca4787bb00e9018e006805b0ba2142c031801e80b7003402b80430ba2172c0c0805b0a220014788405b801a015c02185d10b96060402485f107aa523c1d18b330516007ca70805b2bda0f4a02dc05b07a6588422e8569143e3ccc21e8f2880b739bc22e805a810f254c7524057801a010c02487bf07be1ef42f883d50f760f6c2e885c50b965b641a78c1700ae2ccc28895f9003e0acca008087111e159c098814505860eac119870106920a2404a85690efa212c0c884ad1a61021e7bf8e77090e3e1202bc00d0ba2172c60b87bb2a56015c1d180758d26018e0418e7680af0034a9585c50a1657e403a4043801a0f7c1ea85e9043e4dd402b96f71dfe05942e2816b010e5b64021850b0a22018c5aa8f4f00eb50041e94063875607cc42a4043801a5bdc2f4937502ca171404b821f00861eec159808f012a0b840c88f41001a171402483d507b601d476481b900c61dc204bc00d0be20f542688235288e06ea047c7bb07460254041808f2bca39da043c00d0f76086c0434057801a172c02b408f83223d0202bc00d0bd24dd402b85e70eca1714a00800d0bd2087c0b5937500ae179c044c7652a560f4a043c01f1816142c347405b9d0a3a2c2428e8080af00342f4821f26ea010c1ea87bb113e030c099851127be57e417d8889012a17442e582b3003e1d94a4d8191280239cc7aa84871ea100e6559800c80431014043805b004209043c680388043)))) (q (q (ReplayFast.packedGroup 6 0x14b200cd2ad09420154041807f00f612549af8019023a41d47c994e125de02144ec80878aaa50da042c11d0aca128424a935f20ea3e4c06c84cd0bfe162c2c692dd24ca158c0e1875d242e564c9b74019a9524bbc35696490bfa2f8ca8a926509b647149b6918505be028400c4055892a128402a935f010a52a4977964918ce17f45f1926525ba136c8e280310cb64612042c4a1092a01549af90751f26047404281030a3a17fc266846108d200240038810810b1964a7092ef02d6461408e856520ea3e4c06c84cd0bfe162c2c692dd24ca0d84018885110a6207423e8f35010a485c8e2804b010e52aa02ac4951f26028c03880ad0166159408a85850b0e580496e926124e64ba4a7080550d164bb41b08031109a2144a03881d049a3cd40cc83252422050434840b3811e19da056c10b021e19ac0a240a3803e043c31b407181ba046426680a9040215eca00847700265812031c0630916125c8fd4063a40e1204900405f8d4242c202cc063221a12549a7404580b2017c00181f9008a151a02fc003005e04143148059011a06c405181f680b300bc08280030c52107a022c00301b205a401781050c5207e404681b1018a000c0fc8175005e016406c818501aa05dc22b82b3019a01144164059800607e4b10841e80a7124c24590b0808b31bc72480b51c0500ce1cf87dd17722fcc4778be6805f000c076402b8eba158a00cc019031606343ed4019847a19e42bc8853101a09ac0c780ee8007000c00c802f01ee01c40158041144e11a4059804e805700bc48f802b0032000c07b80710d9a1cfc0bc93f88057028c0174003803200bc001813500b200ac029808f008a00ca029c019000603dc029897b068619b442e820e80570164017802b0d32013a015c0190056023c0c1404f81f2017c061402b800603dc2348007009e00ac00c802f041e02a40de81d3015a03041d0814c815b03dc0158019000611a4003804f0152002c10781d3020605640db40a9820604642a0820080b30164001813501ee02b4175828b281202a434d80d2815b0164001813501ee01c47f780d3015250242349597000e03c446540a9805e0ddc0548126806f4a24368928c803300bc05680370032016407cc10d00be4c6200cc037015a03dc00c8465005e03e408680fb024f1d0c88f933f090e4d5a086c05f0e6e4dc207dc0f70032119401b802f01461b3207cc0ad251d00de00c80d3006d02b607b801908ca00bc03880a90dc61cfc05680d381ee01c4aa240a9805e034c07c86cd00b21d2405440f98e7600ba069c02f00be00bc061c7490e624c7205ed4e108f60a2a056c7490e624c741f09301093e1214875847b260d017e39587430e764c6a02dc455040100660388019278e00da00cc019006f247c01740198032037402c805a803301c47f7801901f203dc0089431036a004c21780ff0f76199c001803700b604d4a5c83d707920f74056857d0a5100dea70951505da0f742c54019a84a000c027803700e23fbc07d87bb0cca199c07b805b036a524c3d580cd06a220b402f80d30bea12cc0ff8019018605fc05e40d38cce1eec001804f284a016c03881b50f563fbc07d80cd06a220b40829493006e061c09080bda4720e64284809f813e47a202fc071019a20b4082800301ee04d408086db030d016e2d3803780e23fbc07d80ff0f76000c07b868d286e119c00480072862013ca1280370bfe06d406e805f06a2074a01bc0f708ce002c333801b0a5100be017803701ee01c402d80410d1a11a4059c179278d016e01b80f7000604d4017940900af0a2cba08290805f00dc0178071000603dc71c813300b20f4c366805b00ae02cc0a9405b806e01c400180f71c7200bc02c83d30d9a04c4086805702a612149439143233e016c141927c80b7554416a884f10ce02f2017c0f700e21c0407b8071006e1cfca8693f9085e04cc001832d005e55146dc869901a6169c06e805b105a0e241cc83d3050604c421340d3a9c2034a02cc00300b100de09380711c0601c401b80f7000650240cd82bf07c206b20cdc1792dc500de01b805302660f4c09881ab12e20a0c36980f700e238e40cd85a7011e39220e5d1a1090a469a0d5c03700a60f4c09380711c0606ac09882f103960a0c36941cb839612140ea81d12541075621b928e83a306ac098828305e1072e0d5813105e200dc029872905064a6a0d5c0711b01067e0ea849103a2072c2509323240e39e492e40f181fa0a2c148827d27e5017e00180f7033e07ec085846508ce199c332800b0a5207fa029c00300a500de03880f7006e07a439f8e3900be000c082897a80bf000c02b810d07a61b1c0988153090a467c9439143255e0b6402f80f10d5d054e8a284bf2549027e8f1848523c100de01b86c129c203dc331819f013e169c232802b08d2054c02081ea813f00dca7080f70d82198c04f84650b4d027ea7080f7033e054c04f831b005611a40e9825f0379027e08180fd01ee04c411981ab032a002c23489aa806f081401b813112e100de10282cf01ee198c0018135006e082432081da806f03dc3368003026a217401b8663013e1b1418d8465005611a410781d3037a0dbc52d409f81ee19b4001813510ba01c41028037105a198c71c897b041e119404f81ef1c91083e08e81030a3a080201bc0f70006067c01b897a840b) (q (ReplayFast.packedGroup 6 0xf4c01e8069009a57940058195056e09b449a403d811e033404480110006003400483d300ca110c01e400980220024082808901e60334047959108f2500460b80748113004400482070112566405984cf018502260048011040e000c0068105019a023c05084cf0286100c2c98088816700440068443020a033404781730b2600f61cc809f007a01ea050c0110232002406c82010086041404780a0815b1cac187800080eb040441640398eca54aa008c00d00220dc423c80ef007204140068011019a101c3e283712952319c03a837b1281004600681052b22107a004c00d020a033400f800901c6034c00880dd2b2200e634a81c90d56433a008c009020a564400881190072038c0698009019a007c082808f06823ddc0e48e74802300240828c67015a00e407180d3020a0024a5480cd003e003404780110166082407e834081671a540e4837b076e030405984b900de43dc0c88604818316c46f3818f19bd02b606080e301a6041400480cd003e00340478c6729520dec1db80e9015a02ca074c06f032226cc66784e30cf5025604a82b28073010c01c40e388f20022069c009001a0414047801101de046406e80431e7e0d02050c18702925b741c2401180120414ac8400981420024066801f001a0f4c1cc8011013e00f60e280e88023000c066808f2a56019401e8011002601ac3b280d3032d002600680a100120f4a069d06701c500260018105019a579400480df0412030ca1897110ea6145a061c04301ba0464082808f01ee0802050c00d083d021e06190ba810b034c92e849524b1017602e87470e82021a02fc05f010a1f8c22040858c4e1cec930405f8e8e11bc313405d81420212006c11b020a0334047800d004e017c02e80fb003e1a3408040fb801a010c06e81190236041404784cd0bfe03ec00585292dba1d843d840fb801a010c08d811901ba13342ff808f019a041402f805d004e110c001846b0cce14a4009809d0202023620387dd17dd017602180dd0232037c23584670cce133402e405f819a0034001811900be0104405405f811e5804148400d819a041402f800d01fa023407d8a5b046608d4216904a81f7023c066805f001a03f4046960108d6198c07d82371be903ee04e8290801b017c046808f001a0104214813d2c02264c825400dad52119c0b2816d0019017e047805f02e206cc047805f01b605a402a8443020a033407d8113026601ba089c40101f3011c025812080bf023408980fb02ea03342218055011e04d40238041009618ac07c805f01b2101c27586f90fba14f209ac113011e100207dc105019a037c07d4113819a110c0468055020a04d402380410096037caac811317362dec066805f0fbe101a09ac0cd08860234082806f00aa023c23380d902d203ec099c133012b1fec0c8809481f7023cb008105019a03ecaf2828c826748a4917848b24550236221808f011a1004022411b82360334753808f2c02041410481b907960f641a38f3f1e1e3dac1958f768237082c104808f2c020414066811b0b6e1a9c0db411b819a3a9c2f985eb08865c54139811b01d616b403d40298a6600a2098c0030a2d049e0f390d2822f42fc85c849b2181043e27e8b96821b220c66740d18322034202fc05f00a503ee06f81b906e64e4c3d8405f80be3b8c0e181cf091a491a061d0c1091642f202fc05301863b8c0e290c1091642ea029c05f00a6481c246920e81f3007cb19845d0d3d03de9fb830b0f61014e02f8053092a480a02cc05926ce4484246935a81e31e1c3ee8dc880c7018c0f040ef83e619fc24f849524a1035613d84950d0d034e246849324bd031e869848b2199030e87890ef091643ca060c0fd01d502d62b69102815b01b405640b38006085a056c003014755ac3ac40a180061cec3a1930a810f1d3498c408580064c343a493608033006404290d4804f010c06e81192bf2012c2a784db099a135c1008667004e05240858528810b4aec24992d280f7007c07987fa80e338143f18e548057524c5f74027809605249cf96788033006486a849f25a50066042801920fe00ac95694e125e63e4c03d80ad08f2356c93392dd06c200c44268851280e20740388565023a15ec08a8f3509a6580490c918725ce53fc01386830cc609349ff83250ec901c603d8d5b25ba5384979847924ce00c4429847d1f2601c49b0867717c6153c8e49219022e219203dd4e125e603647c9802f26d6128c9b084cd00f64b74043964900de15ac93340878d6a3e4c2b2811d0bfe163493383610062214440e88e11e6a0db490c959326e5021600c907f1f264ab403fc5fd023a021c0638009000e4ffc408866308ca15140c0402ba23e00667c9801921fa3a3c02a802f22360f9c889802b2246564c85a808501b2133403d94e125ba438403f8565023a17fc2c686cb2185021634e821308d2002400385fd1022075a015c05522360f9c8898e8f1f2600ac96e859100f61afc633808727fe001c063407b81b21334359402b80aa446c1f39113005e3a3c7c9875d00f6036426694e121c201fc2b2811d0bfe163401590c280ff01bcb24856b218501ee7478f932812437432c852b005242d42fe811d010d015608280b2803312549568055003201ec2fe8f9300e219dc2a79211038611e4930407b80aa12547c9858700f601c4963407babf2) (ReplayFast.packedGroup 6 0x10c23487530ef600742e14013802203cc00f800301020104021809d00de01a42538eb4801b00440018007001e215c2ac815d01e6007c006801301021a34020804308d20274037877b00d2129c238801d83760e7c2bb400d8022000c003800f10ae156407989030b4e50245138753058e0032009c003001e004c6598b4906063212009c0db0022008420283ab049e293c00e400f802203cc00f8003020e00d406d800f002600b4a498b3f080a00dc00e806d00d601a4003803b2812010c144806f073e129c2379194806f000c016801101e6007c01b8083006a081c0838e6b000e429c854848f0936429403f90a2805b00dc0078013292622c417e8c928027524c007801319ae1f74659401389e20044079801f006e020c0078cb3005a000c0098895104a055c65383870b2e006c0874013802632ca016c1291032225c009c3ed0026055c653400f806e003c02289072926208400880f3003e020c2788047016e04a4702862d0192204c40c9387112e00b41f48ddf007a36ea023c037001e0114a4988b71c090116a498037002203cc00f8083006a13c40228405008e1a140588142808f1f744584045800600dc317800f2926208400880f3003e020c2788045122602dc3ee8416808b011468682fd19dd011618182f91ab900de0018b490006003c01b8b9c807b001c1e04037a9261f740018b7a806b00d401e8003006e524c00789370fba2dea01ec03700062d2201bc01101e6007c01a8003007a0114003801101e6007c041800321a2240c8a48111006d0116001801101e6007c01a803d0106001c86895792cbe059c96780010f8e241a01ec4a70aea043c09c810c806b00d400181071dbe03cc770807f000e067201ac035007a000c083801101e6007c0228b97094e001c8d240458086069484f40438d1a00e608a81cc806b010c058803d01e600e4020846900f200d2021c03d0006041c021801101e6007c0018045224a3b740b58e7b2612199405380a9041e048c5cb84a7214d011607980110006024a021c003020e0044079801f01064494481909e807b000c083803b8396467a01cc01101e6007c0418003020e427a019c13703be108a018c02f00de09643fd80950106129c85f8705114d00a672f87e31c1900263988008804f19bc03b85228047001c017401996fa1f745d040138816312a008c0070022004c1da87b70f72319c0d1831a80270ed400580f30f72004c02096a080270044ac885a68023047409780bf0216004410981e4802302640858013002207f2009c10b01320c6c0d48012802b1edc23f80ab0635004e9ff847f0cde198c3db83ad031100461d6811d02de042c09781a7034202bc3cb80a4801b03cc05c814a8017001c07640098d521b24a2f8030800f002c0828007001a0024011806d014500260098007801600340478015000e0154063848d092a4ae2003c00d00161d6c006800900aa023c0058015019a004420387ab00b21f1c30f810529265804b548007004e0a2c02b80332b2e24c2008c08f001a002c00a80110096100200ac4730eb50046006869f001600343ad808f2d52009c003800d00121eac082801100321c2ca008014804f002408280cd03c5006604780f92d5100560008019038602d2008c3ab0011002e0068105011e002c00880152d525644011c27b01aa1aaa00ac10514dd00460058023001a023c00a83712d52504407c80eb01fa003400483710096014c04796010f5a1eac08280cd01be006400883a707360554068870a8023004404a879f02c100660428086802b002c006808f08e6107a008c32f0fc603d2005c023001a023c0138019002a002c0088029018a1a32014c0270027003420f4011804e00640068041083d002e004800d0f5a002c02081f10f821b0a005c009019a0ec41cf800b001a027400980110052155a008c1050021005600c8023004e041401d8039002a0046008806e802b524c02240118012033414187ab000200343d68105011e002c008970707560e7c1d882851b7222a401e94550d06198c33281b50e3a0054021815b01e2397a021d21d241a47cc9098269243500563ae833104ce15b40c991f1241647d400a9208807b07c41988062807300ec004800d019a01742ab800b013a0e7c1d8801300530414004805d00de003402f80fd125e08e40844019801a009c1b8808f0032588409f8091256a15bc9624019801a00240ba802700320dc43d5808f01b213ac0b4804708d64f1c05684c0804f0034082808f2b2219dc0ba827b030a18a40484023819a20b2006c0cd001a11e404781052b22500400384770cc611ac01480dd0232010c011800301e605ec0398027012900a69179227093e42da011d401000e0d041068207041607d460b8022804f0ec4004400d80060334006801107a63a9c01340118012033404783ab0071003600487ab0002000c3d68105011e003400883ab050a01bc01e804d01e61a340af809f0eba00a42b680e6805349c401492a4809b016c2b692b923c64afc026927080b748bc8e59235244201363a4844e807b282c9114011801a00243d5800100060414066806f04620044a49807a8023175c2498518801b000c08280cd011e002c1e9800d01ba046452d81b908d6119c1048667099a016a006c39f0011002e0048105073e0132004c105019a003400880030012))) (q (ReplayFast.packedGroup 5 0x400e8023000e000400683b500520084020809d00d2069c001802a805305440119707008200fa006c023001a00141da82b6801b0014011800d0006001c1418c7b0a2e000c00380d90ae500360118003000e00341da840718120ec43e282ff02121c2498a400d8762008c0018001000e0014142839f001a0084513802909b6002415686a319ea4c4439d93128053008c0e08041000e010c234869d0f5e04b42bb4021800200fa006c10301b20082004c4d9121500160008007003900060028029076a0ec4006802300de000ca54817b2c925644a8a8c670046001c12c87fb0106129c87c911921be447408b80010d120022006c023000a0ec403783b500522f8c00180070cfa003426d817b04b21fec253909c801b008c0068029876a00bc0028007005200cc06c816301c203f41d8803080670014a8a8758805f001c0198029800a564200cc0230031009601487d90049001600380ed00760012015c007005e01bc01f804707c200ac02280410096037c0e3402b803e302406c80e501fe00aa023c007005e01bc01f81030256039423184d901fe0114604802b98161f7c0154045894e00bc96592cd03ce1cec66a809d032201a4916403f800e169a01ec4a700dd00ee06c813a806f001c0a34035982e54a2008c01100e100b600887d9019d009e3689288803b079c1014013800e000c1128012802b001c001811d012e02fc0ee8013004e00cc23d965f0cc6035c0c44013800e000c04d400f8006002a006c0030a2d00160988003800e03cc00980030022007c03e83ab002a02ea001c00d01fa003c00e801101e6007c009808300fa0824001812f030605f400281d3006a00b41099215093e47fa01ac4a123d100b690a87af092611fc902401380260076003814f0019004e00380f300260074ac885fd03b5007600880f30006004c0378007001a03f400e810301c9007600f84a700424342009c007001a03f4079812f00260074010c68d0b4d007600381270027003407e812f004e004c00e89990ea611fc06b8696803b003c00680fd041203cc0088003024a1534a1a8ec5056e412c065859b2cf2074a009c00d01fa58b4b519424801f0f34024400da9260034007800703b5003e007800d002203cca04801f0fd60a2c05e800703ce4b2c0cf90d2801b003c008800310ae1564003800d003a00ec0098021013a01a40d74021801e00440018857000e003400e85590076004c76d94cb035d004e00780110006215c2ac8013059e03cc00f872700de129c0c88021013a159c01f80df227248f426392628043129c028806924a6496c7559262803b0044001800702ba03cc513868d0082) (q (ReplayFast.packedGroup 3 0xc07f8011005a000e0058023023a01bc0028007011a000c07e80ff012a129c91640058046047407e81ed011a01bc253800701fe003c03390d0800300540098001000e084c3dc4001800e03b40118005076a0ec40068001094e01bc01c85750036000c01240018002003400283b5050a0ec41d582830012000c604803f144e013a004c017007e008c00f80030012018401340178046006c00e8003094e01bc01c80170082047a00bc023094e01bc01c85750036000c0038081002e37f401180390612006200bc023094e01bc01c85751c16022c00b8035065e076200ec0030211006e01187c5003600f4203400d800e) (ReplayFast.packedGroup 1 0x604bc0028003006e0002002c023000a145c00540058006001c0df4003a926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36918 : (runProg 6 (evenMask 217) (s36918,get4 s36918 0) p36918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h62 h64 h80 h84 h88 h100 h103 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R Z6480 u88 88),(R u1 Z3 1)⟩,⟨Z618,Z4234,(R Z7251 u116 116),Z618⟩,⟨(R u93 Z1531 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z5727 u39 39) u103 103),Z2329,Z2329⟩⟩,⟨⟨Z156,Z3581,(R Z6658 u116 116),Z156⟩,⟨(R u84 Z1018 84),Z4491,(R (R Z7419 u16 16) u80 80),(R u84 Z1018 84)⟩,⟨Z1819,(R Z5212 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3811,Z6846,Z347⟩,⟨Z1211,Z4671,(R Z7648 u88 88),Z1211⟩,⟨Z2048,Z5438,Z2048,Z2048⟩,⟨(R Z2784 u126 126),Z6154,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z508,(R Z4083 u100 100),Z7004,Z508⟩,⟨Z1413,Z4855,Z1413,Z1413⟩,⟨Z2220,(R (R Z5562 u39 39) u103 103),Z2220,Z2220⟩,⟨Z2992,(R (R Z6313 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z6528,(R u65 Z32 65)⟩,⟨Z722,Z4336,(R (R Z7293 u16 16) u80 80),Z722⟩,⟨(R u93 Z1581 93),Z5064,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),(R Z5757 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z6736 u88 88),(R u1 Z195 1)⟩,⟨Z1091,Z4530,(R (R (R Z7438 u16 16) u80 80) u116 116),Z1091⟩,⟨Z1835,Z5247,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6040,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z3868,(R Z6872 u116 116),Z372⟩,⟨(R u93 Z1299 93),Z4740,(R Z7691 u116 116),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z5469 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2837 u103 103),Z6192,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z543,Z4122,(R (R Z7073 u16 16) u80 80),Z543⟩,⟨(R u124 Z1449 124),Z4888,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2241,Z5601,Z2241,Z2241⟩,⟨Z3042,Z6350,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6564,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4390 u39 39) u103 103),(R Z7336 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5121,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2457 u16 16),Z5806,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z273,Z3691,(R Z6773 u116 116),Z273⟩,⟨Z1140,(R Z4563 u100 100),(R (R Z7459 u16 16) u80 80),Z1140⟩,⟨Z1945,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z6074,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3994,(R (R Z6935 u16 16) u80 80),Z406⟩,⟨Z1348,Z4772,(R Z7756 u116 116),Z1348⟩,⟨Z2164,Z5499,Z2164,Z2164⟩,⟨(R u64 Z2854 64),(R (R Z6236 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z565,(R (R Z4160 u39 39) u103 103),Z7149,Z565⟩,⟨(R u29 Z1477 29),Z4952,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2271 124),Z5638,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6408,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z6606 u116 116),(R u1 Z102 1)⟩,⟨Z936,Z4434,Z7372,Z936⟩,⟨Z1755,(R (R Z5157 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z5856,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3737,Z6813,Z295⟩,⟨Z1169,(R (R Z4623 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z1169⟩,⟨Z1968,Z5302,Z1968,Z1968⟩,⟨Z2731,(R (R Z6112 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z488,Z4036,Z6961,Z488⟩,⟨Z1380,(R Z4816 u100 100),(R Z7803 u116 116),Z1380⟩,⟨Z2187,Z5536,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z6278,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z4203,(R (R Z7192 u16 16) u80 80),Z593⟩,⟨(R u93 Z1498 93),(R (R Z4983 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5688,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6442,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z6488 u88 88),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4251,Z7260,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5032 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z5733,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3593,(R Z6666 u116 116),(R Z165 u20 20)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4511,(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z1823,Z5216,Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z6002,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3823,Z6851,(R Z351 u103 103)⟩,⟨Z1221,Z4692,(R Z7660 u88 88),Z1221⟩,⟨(R Z2055 u39 39),Z5449,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2796,Z6164,Z2796,Z2796⟩⟩,⟨⟨Z512,Z4088,Z7037,Z512⟩,⟨Z1425,(R Z4861 u100 100),Z1425,Z1425⟩,⟨Z2225,Z5571,Z2225,Z2225⟩,⟨(R Z3023 u60 60),(R (R Z6320 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6540,(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4342,(R (R Z7298 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z6742 u116 116),(R u65 Z232 65)⟩,⟨Z1107,Z4535,(R (R Z7446 u16 16) u80 80),Z1107⟩,⟨Z1840,Z5253,Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z6048,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3876,Z6892,(R Z378 u16 16)⟩,⟨Z1316,Z4747,(R Z7735 u116 116),Z1316⟩,⟨Z2133,Z5476,Z2133,Z2133⟩,⟨Z2841,Z6200,Z2841,Z2841⟩⟩,⟨⟨Z547,Z4136,(R (R Z7078 u16 16) u80 80),Z547⟩,⟨(R u84 Z1453 84),Z4907,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2246,(R Z5608 u100 100),Z2246,Z2246⟩,⟨(R u124 Z3082 124),Z6362,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z6576,(R u65 Z69 65)⟩,⟨(R Z905 u20 20),Z4403,Z7345,(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z5819 u39 39) u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z281,Z3712,(R (R Z6782 u16 16) u80 80),Z281⟩,⟨(R Z1145 u88 88),(R Z4576 u100 100),(R (R Z7466 u16 16) u80 80),(R Z1145 u88 88)⟩,⟨Z1949,Z5279,Z1949,Z1949⟩,⟨(R (R Z2650 u20 20) u60 60),Z6082,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4007,(R (R Z6939 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4776 u39 39) u103 103),Z7771,Z1355⟩,⟨Z2173,(R Z5511 u100 100),Z2173,Z2173⟩,⟨(R u64 Z2858 64),(R Z6246 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z573,Z4167,(R Z7158 u116 116),Z573⟩,⟨(R u93 Z1486 93),Z4961,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2278 124),Z5656,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3237 u61 61),Z6416,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z6616,(R u65 Z116 65)⟩,⟨(R Z960 u20 20),Z4447,(R Z7384 u116 116),(R Z960 u20 20)⟩,⟨(R Z1761 u100 100),Z5164,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2509 113),Z5958,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z299,Z3758,(R (R Z6823 u88 88) u116 116),Z299⟩,⟨Z1192,(R (R Z4631 u39 39) u103 103),(R Z7571 u88 88),Z1192⟩,⟨Z1973,Z5420,Z1973,Z1973⟩,⟨(R u62 Z2749 62),(R Z6122 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z496,Z4051,(R Z6971 u88 88),Z496⟩,⟨Z1386,Z4820,Z7808,Z1386⟩,⟨Z2198,(R (R (R Z5543 u39 39) u100 100) u103 103),Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z6288,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z600,Z4211,(R (R (R Z7196 u16 16) u80 80) u116 116),Z600⟩,⟨(R u29 Z1502 29),(R (R Z4994 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z5697,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z6456 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z6500,(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4318,Z7267,(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),Z5041,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5739,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u84 Z173 84),Z3614,Z6680,(R u84 Z173 84)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4520,(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨Z1827,(R Z5225 u100 100),Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6014,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3847,(R Z6857 u116 116),Z356⟩,⟨Z1254,Z4708,(R (R Z7667 u88 88) u116 116),Z1254⟩,⟨Z2076,Z5458,Z2076,Z2076⟩,⟨Z2817,(R (R Z6176 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z519,Z4095,Z7054,Z519⟩,⟨(R u84 Z1441 84),(R (R Z4868 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z5577,Z2232,Z2232⟩,⟨(R u124 Z3030 124),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z6548 u116 116),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4354,(R (R Z7302 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),Z5098,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),(R Z5778 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z247,Z3653,Z6756,Z247⟩,⟨Z1116,Z4551,(R (R Z7450 u16 16) u80 80),Z1116⟩,⟨(R u109 Z1917 109),Z5259,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z6058,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,Z3881,Z6908,Z386⟩,⟨Z1327,Z4754,Z7741,Z1327⟩,⟨Z2153,(R (R Z5484 u39 39) u103 103),Z2153,Z2153⟩,⟨(R u64 Z2845 64),(R Z6210 u116 116),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z556,Z4146,(R Z7109 u88 88),Z556⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4916,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2253,Z5619,Z2253,Z2253⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z6378 u116 116),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3503,Z6586,Z88⟩,⟨(R u84 Z921 84),Z4418,Z7354,(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5140 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z5828 u39 39) u103 103),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z286,Z3718,(R (R Z6786 u16 16) u80 80),Z286⟩,⟨Z1149,(R (R Z4592 u39 39) u103 103),(R (R Z7472 u16 16) u80 80),Z1149⟩,⟨Z1956,(R (R Z5286 u39 39) u103 103),Z1956,Z1956⟩,⟨(R (R Z2654 u20 20) u60 60),Z6090,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4019 u39 39) u103 103),(R (R Z6944 u16 16) u80 80),Z455⟩,⟨Z1359,Z4802,(R Z7776 u116 116),Z1359⟩,⟨Z2178,(R Z5522 u100 100),Z2178,Z2178⟩,⟨(R (R Z2887 u116 116) u128 128),Z6256,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z580,Z4186,Z7179,Z580⟩,⟨(R u93 Z1490 93),(R Z4969 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2287 124),(R (R (R Z5664 u39 39) u100 100) u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3259 u128 128),Z6424,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R Z6630 u116 116),(R u65 Z126 65)⟩,⟨(R u84 Z969 84),Z4454,(R (R Z7402 u16 16) u80 80),(R u84 Z969 84)⟩,⟨(R Z1788 u39 39),Z5172,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z5966,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3774,Z6831,(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),(R (R Z4636 u39 39) u103 103),Z7614,(R Z1197 u88 88)⟩,⟨Z2030,Z5425,Z2030,Z2030⟩,⟨Z2764,Z6134,Z2764,Z2764⟩⟩,⟨⟨Z500,Z4070,(R (R Z6976 u88 88) u116 116),Z500⟩,⟨Z1402,(R (R Z4830 u39 39) u103 103),(R Z7833 u116 116),Z1402⟩,⟨Z2211,(R Z5547 u100 100),Z2211,Z2211⟩,⟨(R u62 Z2953 62),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z607,Z4218,Z7218,Z607⟩,⟨(R u29 Z1506 29),Z5005,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5709 u39 39) u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z6464 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z6512 u116 116),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R Z4330 u100 100),(R Z7278 u116 116),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z5050,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z5749,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3619,Z6704,(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),Z4525,(R (R Z7434 u16 16) u80 80),(R u93 Z1076 93)⟩,⟨Z1831,Z5231,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6032,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z363,Z3855,(R Z6863 u116 116),Z363⟩,⟨(R u93 Z1286 93),Z4734,(R (R Z7673 u88 88) u116 116),(R u93 Z1286 93)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z5465 u39 39) u100 100) u103 103),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2828,Z6184,Z2828,Z2828⟩⟩,⟨⟨Z536,Z4108,(R (R Z7069 u16 16) u80 80),Z536⟩,⟨Z1445,(R (R Z4878 u39 39) u103 103),Z1445,Z1445⟩,⟨Z2237,Z5592,Z2237,Z2237⟩,⟨(R u124 Z3034 124),(R (R Z6337 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z6556,(R u1 Z45 1)⟩,⟨Z776,(R Z4382 u100 100),(R Z7308 u88 88),Z776⟩,⟨(R Z1627 u16 16),Z5110,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z263,Z3674,Z6769,Z263⟩,⟨Z1121,(R (R (R Z4558 u39 39) u100 100) u103 103),(R (R (R Z7455 u16 16) u80 80) u116 116),Z1121⟩,⟨Z1936,Z5263,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6066,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3982,Z6925,(R Z402 u88 88)⟩,⟨Z1333,Z4761,Z7746,Z1333⟩,⟨Z2159,Z5493,Z2159,Z2159⟩,⟨Z2850,Z6220,Z2850,Z2850⟩⟩,⟨⟨Z561,(R Z4152 u100 100),Z7138,Z561⟩,⟨(R u29 Z1470 29),Z4926,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2266 u60 60),(R (R Z5628 u39 39) u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6390,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,Z6594,(R u1 Z92 1)⟩,⟨Z926,Z4427,Z7362,Z926⟩,⟨Z1723,Z5144,Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z5842,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3725,(R (R Z6790 u16 16) u80 80),Z290⟩,⟨Z1158,Z4603,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1158⟩,⟨Z1962,Z5293,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6102,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4027,Z6951,Z472⟩,⟨Z1368,Z4806,(R Z7784 u116 116),Z1368⟩,⟨Z2183,Z5528,Z2183,Z2183⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),Z6266,(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4195,(R (R Z7188 u16 16) u80 80),(R Z587 u16 16)⟩,⟨(R u93 Z1494 93),Z4975,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6434,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z6640,(R u65 Z130 65)⟩,⟨Z979,(R Z4475 u100 100),(R (R Z7409 u16 16) u80 80),Z979⟩,⟨(R (R Z1813 u100 100) u103 103),Z5186,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2517 113),Z5974,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z332,Z3797,Z6841,Z332⟩,⟨Z1204,Z4655,(R Z7635 u88 88),Z1204⟩,⟨Z2044,(R Z5433 u100 100),Z2044,Z2044⟩,⟨Z2776,Z6142,Z2776,Z2776⟩⟩,⟨⟨Z504,Z4078,Z6994,Z504⟩,⟨Z1409,(R Z4849 u100 100),Z1409,Z1409⟩,⟨Z2215,Z5554,Z2215,Z2215⟩,⟨(R u124 Z2976 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4226,Z7245,(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5011,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2324 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z6472 u88 88) u116 116),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z6482 u88 88),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4235,Z7257,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z159,Z3585,(R Z6660 u116 116),Z159⟩,⟨(R u84 Z1023 84),Z4495,(R (R Z7421 u16 16) u80 80),(R u84 Z1023 84)⟩,⟨Z1820,Z5213,Z1820,Z1820⟩,⟨Z2522,Z5994,Z2522,Z2522⟩⟩,⟨⟨(R Z348 u103 103),Z3813,Z6848,(R Z348 u103 103)⟩,⟨Z1215,Z4678,(R Z7653 u88 88),Z1215⟩,⟨Z2049,Z5439,Z2049,Z2049⟩,⟨(R Z2785 u126 126),Z6156,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z509,(R Z4084 u100 100),(R Z7016 u116 116),Z509⟩,⟨Z1414,Z4858,Z1414,Z1414⟩,⟨Z2222,(R (R Z5565 u39 39) u103 103),Z2222,Z2222⟩,⟨(R Z2997 u126 126),(R (R Z6314 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z6534,(R u65 Z34 65)⟩,⟨Z724,(R (R Z4338 u39 39) u103 103),(R (R (R Z7295 u16 16) u80 80) u88 88),Z724⟩,⟨(R u93 Z1582 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2381 u126 126),(R Z5760 u100 100),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z6738,(R u65 Z221 65)⟩,⟨Z1095,Z4531,(R (R Z7442 u16 16) u80 80),Z1095⟩,⟨Z1836,(R Z5248 u100 100),Z1836,Z1836⟩,⟨(R Z2574 u116 116),(R (R Z6042 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z374 u16 16),Z3873,Z6875,(R Z374 u16 16)⟩,⟨Z1304,(R Z4741 u100 100),(R Z7699 u116 116),Z1304⟩,⟨(R u109 Z2121 109),(R Z5472 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2838 u103 103),Z6194,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z544,Z4123,(R (R Z7074 u16 16) u80 80),Z544⟩,⟨(R u84 Z1450 84),Z4894,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,Z5602,Z2242,Z2242⟩,⟨Z3044,(R Z6354 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z6570,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4392 u39 39) u103 103),(R (R Z7337 u88 88) u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5122,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2466,Z5807,Z2466,Z2466⟩⟩,⟨⟨Z275,Z3707,Z6774,Z275⟩,⟨(R Z1142 u88 88),(R Z4564 u100 100),(R (R Z7461 u16 16) u80 80),(R Z1142 u88 88)⟩,⟨Z1946,(R Z5270 u100 100),Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z6076,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R (R Z6936 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1349,Z4773,(R Z7757 u116 116),Z1349⟩,⟨Z2166,Z5502,Z2166,Z2166⟩,⟨(R u64 Z2855 64),Z6238,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z567,Z4162,(R Z7152 u116 116),Z567⟩,⟨(R (R u29 Z1483 29) u61 61),Z4955,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2272,Z5643,Z2272,Z2272⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6410,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,Z6610,(R u1 Z103 1)⟩,⟨(R Z957 u20 20),(R (R Z4438 u39 39) u103 103),(R Z7377 u116 116),(R Z957 u20 20)⟩,⟨Z1756,Z5158,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5859,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3738,(R Z6819 u88 88),Z296⟩,⟨Z1170,(R (R Z4624 u39 39) u103 103),(R Z7505 u88 88),Z1170⟩,⟨Z1969,Z5303,Z1969,Z1969⟩,⟨Z2734,Z6114,Z2734,Z2734⟩⟩,⟨⟨Z489,Z4046,Z6962,Z489⟩,⟨Z1381,Z4817,(R Z7804 u116 116),Z1381⟩,⟨Z2188,Z5537,Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z6280,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4206,(R (R Z7193 u16 16) u80 80),Z594⟩,⟨(R u93 Z1499 93),Z4985,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z5689,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6444,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z6494,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4252,Z7261,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5734,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3594,(R Z6668 u116 116),(R Z166 u20 20)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R Z4515 u100 100),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1824,Z5217,Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R Z6008 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3825,Z6852,(R Z352 u103 103)⟩,⟨(R Z1224 u20 20),Z4694,(R (R Z7661 u88 88) u116 116),(R Z1224 u20 20)⟩,⟨Z2070,(R Z5454 u100 100),Z2070,Z2070⟩,⟨Z2809,Z6170,Z2809,Z2809⟩⟩,⟨⟨Z513,(R (R Z4091 u39 39) u103 103),(R (R Z7038 u16 16) u80 80),Z513⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4862 u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2229,Z5572,Z2229,Z2229⟩,⟨(R u124 Z3026 124),(R (R Z6322 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z6542,(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4350,(R (R Z7299 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),Z5089,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R (R Z6749 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1108,Z4536,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1108⟩,⟨(R u45 Z1879 45),Z5254,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),Z6050,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3877,Z6894,(R Z379 u16 16)⟩,⟨Z1321,Z4750,Z7736,Z1321⟩,⟨Z2136,(R (R Z5481 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u64 Z2842 64),Z6202,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z550,Z4138,(R (R Z7080 u16 16) u80 80),Z550⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4910,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2247,(R (R (R Z5609 u39 39) u100 100) u103 103),Z2247,Z2247⟩,⟨(R u124 Z3088 124),Z6366,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R Z6578 u116 116),(R u65 Z70 65)⟩,⟨(R Z906 u20 20),Z4404,Z7346,(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5133,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5823 u39 39) u103 103),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z282,Z3713,(R (R Z6783 u16 16) u80 80),Z282⟩,⟨Z1146,(R Z4587 u100 100),(R (R (R Z7468 u16 16) u80 80) u116 116),Z1146⟩,⟨Z1950,Z5280,Z1950,Z1950⟩,⟨(R Z2651 u20 20),Z6084,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u100 100),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u65 Z446 65)⟩,⟨Z1356,Z4779,Z7772,Z1356⟩,⟨Z2175,(R (R Z5513 u39 39) u103 103),Z2175,Z2175⟩,⟨Z2859,(R Z6248 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z574,Z4170,(R (R Z7173 u16 16) u80 80),Z574⟩,⟨(R u93 Z1487 93),Z4962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2280 124),Z5657,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3254,Z6418,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,Z6620,(R u65 Z117 65)⟩,⟨Z962,Z4450,(R (R Z7398 u16 16) u80 80),Z962⟩,⟨(R Z1762 u100 100),(R (R Z5166 u39 39) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3759,(R Z6825 u88 88),Z300⟩,⟨Z1193,(R (R Z4632 u39 39) u103 103),Z7590,Z1193⟩,⟨Z1974,(R Z5421 u100 100),Z1974,Z1974⟩,⟨(R u62 Z2754 62),Z6128,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z497,Z4055,(R Z6972 u88 88),Z497⟩,⟨Z1394,Z4821,(R Z7818 u116 116),Z1394⟩,⟨Z2199,(R Z5544 u100 100),Z2199,Z2199⟩,⟨Z2942,(R (R Z6294 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z601,Z4212,(R (R Z7197 u16 16) u80 80),Z601⟩,⟨(R u29 Z1503 29),Z4997,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z5698,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z6458 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z6502,(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4326,Z7269,(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z5043,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z5742,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3615,Z6692,(R u84 Z175 84)⟩,⟨Z1042,(R (R Z4522 u39 39) u103 103),(R (R (R Z7430 u16 16) u80 80) u88 88),Z1042⟩,⟨Z1828,(R (R Z5227 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6018,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z357,Z3849,Z6858,Z357⟩,⟨(R u29 Z1255 29),Z4718,(R Z7668 u88 88),(R u29 Z1255 29)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5459,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2818,Z6178,Z2818,Z2818⟩⟩,⟨⟨Z522,Z4099,Z7057,Z522⟩,⟨Z1442,Z4875,Z1442,Z1442⟩,⟨Z2233,Z5580,Z2233,Z2233⟩,⟨(R u124 Z3031 124),(R (R Z6330 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z6550,(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4356,(R (R Z7303 u16 16) u80 80),(R Z772 u80 80)⟩,⟨Z1604,Z5104,Z1604,Z1604⟩,⟨(R u109 Z2411 109),(R Z5782 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z250,Z3656,(R Z6758 u116 116),Z250⟩,⟨Z1118,Z4552,(R (R Z7451 u16 16) u80 80),Z1118⟩,⟨(R Z1920 u103 103),(R (R Z5260 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6060,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z392,Z3885,(R (R Z6917 u16 16) u80 80),Z392⟩,⟨Z1328,Z4755,(R Z7742 u116 116),Z1328⟩,⟨Z2156,Z5488,Z2156,Z2156⟩,⟨Z2846,(R Z6212 u116 116),Z2846,Z2846⟩⟩,⟨⟨Z557,Z4147,(R Z7111 u88 88),Z557⟩,⟨(R u124 Z1458 124),Z4917,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2255,Z5620,Z2255,Z2255⟩,⟨(R (R u124 Z3101 124) u128 128),Z6382,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z6588,(R u1 Z89 1)⟩,⟨(R u84 Z922 84),Z4419,Z7355,(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5141,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z3719,(R (R (R Z6787 u16 16) u80 80) u116 116),Z287⟩,⟨Z1151,Z4594,(R (R (R Z7474 u16 16) u80 80) u116 116),Z1151⟩,⟨Z1957,(R (R Z5287 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4020 u39 39) u103 103),Z6946,Z459⟩,⟨Z1360,(R Z4803 u100 100),Z7777,Z1360⟩,⟨Z2179,(R (R Z5524 u39 39) u103 103),Z2179,Z2179⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z6258,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z581,Z4187,Z7180,Z581⟩,⟨(R u93 Z1491 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2290 u100 100),(R Z5666 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3260 u128 128),(R Z6426 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R Z6632 u116 116),(R u65 Z127 65)⟩,⟨(R u84 Z970 84),Z4466,(R (R Z7403 u16 16) u80 80),(R u84 Z970 84)⟩,⟨Z1789,Z5173,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3793,(R Z6833 u116 116),Z328⟩,⟨(R Z1198 u88 88),(R (R Z4647 u39 39) u103 103),(R Z7618 u116 116),(R Z1198 u88 88)⟩,⟨Z2041,Z5426,Z2041,Z2041⟩,⟨Z2770,Z6136,Z2770,Z2770⟩⟩,⟨⟨Z501,Z4071,(R Z6977 u88 88),Z501⟩,⟨Z1406,Z4831,(R Z7834 u116 116),Z1406⟩,⟨Z2212,(R Z5550 u100 100),Z2212,Z2212⟩,⟨(R u62 Z2965 62),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z611,Z4219,Z7224,Z611⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5006,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),(R Z5710 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R Z6466 u88 88),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,Z6516,(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R Z4331 u100 100),(R Z7280 u116 116),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),Z5053,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3620,(R (R Z6716 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u93 Z1077 93),Z4526,(R (R Z7435 u16 16) u80 80),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5237 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6034,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z3857,Z6864,Z365⟩,⟨(R u93 Z1287 93),Z4736,(R (R Z7674 u88 88) u116 116),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5466 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R Z6186 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z539,Z4118,(R (R (R Z7070 u16 16) u80 80) u88 88),Z539⟩,⟨(R u124 Z1446 124),(R (R Z4879 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2238,Z5593,Z2238,Z2238⟩,⟨(R u124 Z3035 124),(R (R Z6340 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z6558,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4384 u100 100),Z7311,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5111,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2424 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z267,Z3675,Z6770,Z267⟩,⟨Z1128,(R (R (R Z4559 u39 39) u100 100) u103 103),(R (R Z7456 u16 16) u80 80),Z1128⟩,⟨Z1937,Z5264,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6068,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3983,(R (R Z6932 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1336,Z4764,(R Z7748 u116 116),Z1336⟩,⟨Z2160,Z5494,Z2160,Z2160⟩,⟨(R u64 Z2851 64),Z6224,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z562,Z4155,(R Z7139 u116 116),Z562⟩,⟨(R u29 Z1473 29),(R (R Z4929 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u60 60),(R (R Z5631 u39 39) u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6394,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z6596,(R u1 Z99 1)⟩,⟨Z927,(R Z4430 u100 100),Z7363,Z927⟩,⟨Z1735,(R Z5148 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z5843,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z291,Z3729,(R (R Z6791 u16 16) u80 80),Z291⟩,⟨Z1160,Z4606,(R (R Z7480 u16 16) u80 80),Z1160⟩,⟨Z1963,Z5297,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z6106,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z4030,Z6952,Z475⟩,⟨Z1369,Z4808,(R Z7785 u116 116),Z1369⟩,⟨Z2184,(R Z5532 u100 100),Z2184,Z2184⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),Z6268,(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4198,(R (R Z7189 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),Z4978,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6436,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3577,Z6648,Z139⟩,⟨Z980,(R (R Z4483 u39 39) u103 103),(R (R (R Z7411 u16 16) u80 80) u88 88),Z980⟩,⟨(R (R Z1814 u100 100) u103 103),Z5208,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2518 113),Z5978,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z3799,(R Z6842 u116 116),Z334⟩,⟨Z1205,Z4658,(R Z7643 u88 88),Z1205⟩,⟨Z2045,Z5434,Z2045,Z2045⟩,⟨(R Z2781 u126 126),(R Z6146 u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z505,Z4079,(R Z6995 u116 116),Z505⟩,⟨Z1410,(R (R Z4851 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2217,(R (R Z5559 u39 39) u103 103),Z2217,Z2217⟩,⟨(R u124 Z2986 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z615,Z4227,Z7248,Z615⟩,⟨(R u93 Z1527 93),(R (R (R Z5013 u39 39) u100 100) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5720,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R Z6474 u88 88),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R Z6484 u88 88),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4239,Z7258,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3589,(R Z6662 u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1029 84),Z4498,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u84 Z1029 84)⟩,⟨Z1821,(R (R Z5214 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z5996,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3816,Z6849,(R Z349 u103 103)⟩,⟨Z1216,Z4679,(R (R Z7654 u88 88) u116 116),Z1216⟩,⟨Z2050,(R Z5444 u100 100),Z2050,Z2050⟩,⟨(R Z2786 u126 126),Z6158,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z510,Z4086,Z7017,Z510⟩,⟨Z1416,(R Z4859 u100 100),Z1416,Z1416⟩,⟨Z2223,Z5567,Z2223,Z2223⟩,⟨Z2999,(R (R Z6316 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z6536,Z35⟩,⟨(R Z745 u16 16),(R (R Z4339 u39 39) u103 103),(R (R Z7296 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),Z5068,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,(R (R (R Z5762 u39 39) u100 100) u103 103),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z6739,(R u65 Z226 65)⟩,⟨Z1096,Z4532,(R (R Z7444 u16 16) u80 80),Z1096⟩,⟨Z1837,Z5249,Z1837,Z1837⟩,⟨Z2575,(R (R Z6044 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z375 u16 16),Z3874,(R (R Z6886 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1307,(R (R Z4743 u39 39) u103 103),Z7733,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z5473 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z6196,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z545,Z4131,(R (R Z7075 u16 16) u80 80),Z545⟩,⟨Z1451,Z4897,Z1451,Z1451⟩,⟨Z2243,Z5603,Z2243,Z2243⟩,⟨Z3051,(R Z6356 u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z6572,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4399,(R Z7339 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5127,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2472,Z5810,Z2472,Z2472⟩⟩,⟨⟨Z276,Z3708,(R (R Z6779 u16 16) u80 80),Z276⟩,⟨(R Z1143 u88 88),(R Z4567 u100 100),(R (R (R Z7462 u16 16) u80 80) u116 116),(R Z1143 u88 88)⟩,⟨Z1947,(R Z5271 u100 100),Z1947,Z1947⟩,⟨(R Z2626 u116 116),(R Z6078 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R (R Z6937 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1353,(R Z4774 u100 100),Z7769,Z1353⟩,⟨Z2170,Z5505,Z2170,Z2170⟩,⟨Z2856,Z6242,Z2856,Z2856⟩⟩,⟨⟨Z568,Z4163,Z7153,Z568⟩,⟨(R u93 Z1484 93),(R Z4956 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2274 124),Z5646,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3211,Z6412,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z6612,(R u1 Z104 1)⟩,⟨(R Z958 u20 20),(R (R Z4439 u39 39) u103 103),Z7378,(R Z958 u20 20)⟩,⟨(R Z1759 u100 100),Z5160,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2507 113),Z5865,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3741,(R Z6820 u88 88),Z297⟩,⟨Z1172,(R (R Z4627 u39 39) u103 103),Z7547,Z1172⟩,⟨Z1971,Z5306,Z1971,Z1971⟩,⟨(R u62 Z2742 62),Z6118,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z491,Z4047,Z6964,Z491⟩,⟨Z1382,(R (R Z4818 u39 39) u103 103),(R Z7805 u116 116),Z1382⟩,⟨Z2189,Z5538,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6282,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z595,Z4207,(R (R Z7194 u16 16) u80 80),Z595⟩,⟨Z1500,Z4986,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5693,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6452 u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z6496,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4314,Z7262,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5037,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5737,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z167 u20 20),Z3595,Z6676,(R Z167 u20 20)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z4516 u100 100),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1825,Z5218,Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6010,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3830,Z6854,Z353⟩,⟨(R Z1226 u20 20),Z4696,(R Z7662 u88 88),(R Z1226 u20 20)⟩,⟨Z2071,(R (R Z5456 u39 39) u103 103),Z2071,Z2071⟩,⟨(R Z2810 u39 39),Z6172,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z515,(R (R Z4092 u39 39) u103 103),Z7050,Z515⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4864 u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2230,Z5573,Z2230,Z2230⟩,⟨(R u124 Z3028 124),(R (R Z6324 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,Z6544,(R u1 Z39 1)⟩,⟨Z750,Z4351,(R (R Z7300 u16 16) u80 80),Z750⟩,⟨(R u93 Z1593 93),Z5093,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z5768 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,Z6754,(R u65 Z239 65)⟩,⟨Z1111,Z4538,(R (R Z7448 u16 16) u80 80),Z1111⟩,⟨(R u109 Z1905 109),Z5257,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),(R Z6054 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,Z3878,Z6896,Z380⟩,⟨Z1322,Z4751,Z7737,Z1322⟩,⟨Z2150,(R (R Z5482 u39 39) u103 103),Z2150,Z2150⟩,⟨Z2843,Z6204,Z2843,Z2843⟩⟩,⟨⟨Z551,Z4139,Z7100,Z551⟩,⟨(R u124 Z1455 124),(R Z4911 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2249,(R Z5610 u100 100),Z2249,Z2249⟩,⟨(R u124 Z3094 124),Z6368,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R Z6580 u116 116),(R u65 Z71 65)⟩,⟨(R Z907 u20 20),Z4406,(R Z7347 u116 116),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5138 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5824 u39 39) u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z284,Z3715,(R (R Z6784 u16 16) u80 80),Z284⟩,⟨(R Z1147 u88 88),(R Z4588 u100 100),(R (R Z7469 u16 16) u80 80),(R Z1147 u88 88)⟩,⟨Z1951,Z5284,Z1951,Z1951⟩,⟨(R (R Z2652 u20 20) u60 60),Z6086,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u100 100),(R (R Z6941 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1357,Z4799,Z7773,Z1357⟩,⟨Z2176,Z5516,Z2176,Z2176⟩,⟨(R u64 Z2860 64),Z6252,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z575,Z4172,(R Z7176 u88 88),Z575⟩,⟨(R u93 Z1488 93),Z4967,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2281,Z5658,Z2281,Z2281⟩,⟨Z3255,Z6420,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z6622,(R u65 Z118 65)⟩,⟨(R u84 Z967 84),Z4451,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u84 Z967 84)⟩,⟨Z1763,(R (R Z5167 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3763,Z6829,Z308⟩,⟨(R Z1195 u88 88),(R (R Z4634 u39 39) u103 103),Z7607,(R Z1195 u88 88)⟩,⟨Z1975,Z5422,Z1975,Z1975⟩,⟨Z2757,Z6130,Z2757,Z2757⟩⟩,⟨⟨Z498,Z4062,(R Z6973 u88 88),Z498⟩,⟨Z1395,Z4822,Z7823,Z1395⟩,⟨Z2209,(R Z5545 u100 100),Z2209,Z2209⟩,⟨Z2946,(R (R Z6298 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z605,(R Z4215 u100 100),(R (R Z7199 u16 16) u80 80),Z605⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4998,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2318 109),Z5701,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z6460 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,Z6504,(R u65 Z26 65)⟩,⟨Z696,Z4327,(R Z7272 u116 116),Z696⟩,⟨(R u29 Z1565 29),Z5046,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5743,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z178,Z3616,Z6694,Z178⟩,⟨(R u29 Z1044 29),(R (R Z4523 u39 39) u103 103),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u29 Z1044 29)⟩,⟨Z1829,Z5229,Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6022,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,Z3850,Z6859,Z359⟩,⟨(R u29 Z1266 29),Z4719,(R Z7669 u88 88),(R u29 Z1266 29)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5460,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2820,Z6180,Z2820,Z2820⟩⟩,⟨⟨Z524,Z4102,Z7061,Z524⟩,⟨(R u124 Z1443 124),(R (R Z4876 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨(R u124 Z3032 124),(R (R Z6334 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6552,(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4374,(R (R Z7304 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5107 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z261,Z3671,Z6759,Z261⟩,⟨Z1119,(R Z4555 u100 100),(R (R Z7453 u16 16) u80 80),Z1119⟩,⟨Z1924,Z5261,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6062,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3974,(R Z6920 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,(R Z4758 u100 100),Z7743,Z1329⟩,⟨Z2157,Z5489,Z2157,Z2157⟩,⟨Z2847,Z6214,Z2847,Z2847⟩⟩,⟨⟨Z559,Z4148,Z7130,Z559⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4923,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2257,Z5621,Z2257,Z2257⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6384,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z6590,(R u1 Z90 1)⟩,⟨(R u84 Z923 84),Z4423,(R Z7356 u116 116),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z288,Z3722,(R (R Z6788 u16 16) u80 80),Z288⟩,⟨Z1154,Z4595,(R (R (R Z7475 u16 16) u80 80) u116 116),Z1154⟩,⟨Z1960,(R (R Z5288 u39 39) u103 103),Z1960,Z1960⟩,⟨(R Z2705 u61 61),Z6094,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z460,Z4022,(R Z6947 u88 88),Z460⟩,⟨Z1362,Z4804,Z7778,Z1362⟩,⟨Z2180,Z5526,Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u116 116),Z6260,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨Z585,Z4188,(R Z7182 u116 116),Z585⟩,⟨(R u93 Z1492 93),Z4973,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z5674,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3261 u128 128),(R Z6428 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z6636,(R u65 Z128 65)⟩,⟨(R u84 Z971 84),Z4467,(R (R (R Z7405 u16 16) u80 80) u116 116),(R u84 Z971 84)⟩,⟨Z1811,Z5174,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3794,Z6839,Z329⟩,⟨(R Z1199 u88 88),(R (R Z4648 u39 39) u103 103),(R Z7633 u88 88),(R Z1199 u88 88)⟩,⟨Z2042,Z5427,Z2042,Z2042⟩,⟨Z2772,Z6138,Z2772,Z2772⟩⟩,⟨⟨Z502,Z4074,Z6982,Z502⟩,⟨Z1407,(R (R Z4841 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2213,(R (R Z5551 u39 39) u103 103),Z2213,Z2213⟩,⟨(R Z2970 u60 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4222 u39 39) u103 103),(R Z7229 u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z5007,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z5712 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z6468 u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3427,Z6520,(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R Z4332 u100 100),Z7287,(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),Z5058,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),(R Z5754 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3633,Z6724,(R Z189 u100 100)⟩,⟨(R u93 Z1082 93),Z4527,(R (R Z7436 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨Z1833,Z5242,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6036,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z3861,Z6865,Z366⟩,⟨(R u93 Z1292 93),Z4737,(R Z7678 u88 88),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5467 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),(R Z6188 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z541,Z4119,(R (R Z7071 u16 16) u80 80),Z541⟩,⟨(R u84 Z1447 84),(R (R Z4882 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2239,Z5594,Z2239,Z2239⟩,⟨Z3037,(R (R Z6342 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z6560,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4386,Z7313,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5116,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2435,Z5802,Z2435,Z2435⟩⟩,⟨⟨Z268,Z3677,Z6771,Z268⟩,⟨Z1138,(R (R (R Z4560 u39 39) u100 100) u103 103),(R (R Z7457 u16 16) u80 80),Z1138⟩,⟨Z1940,Z5267,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6070,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3990,(R (R Z6933 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1342,Z4769,Z7750,Z1342⟩,⟨Z2161,Z5495,Z2161,Z2161⟩,⟨Z2852,Z6228,Z2852,Z2852⟩⟩,⟨⟨Z563,(R (R Z4158 u39 39) u103 103),Z7145,Z563⟩,⟨(R u29 Z1474 29),Z4932,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2268 u60 60),Z5632,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6402 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,Z6602,(R u1 Z100 1)⟩,⟨Z928,(R Z4431 u100 100),(R Z7364 u116 116),Z928⟩,⟨Z1736,(R (R (R Z5149 u39 39) u100 100) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z5846,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z293,Z3733,Z6801,Z293⟩,⟨Z1165,Z4608,(R (R Z7481 u16 16) u80 80),Z1165⟩,⟨Z1966,Z5298,Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z6108,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4031,Z6954,Z478⟩,⟨Z1370,Z4809,(R Z7797 u116 116),Z1370⟩,⟨Z2185,(R (R Z5534 u39 39) u103 103),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R Z6270 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4199,(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),Z4979,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z5683 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6438,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R Z6654 u116 116),Z141⟩,⟨Z988,Z4486,(R (R Z7413 u16 16) u80 80),Z988⟩,⟨(R Z1815 u100 100),Z5209,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2519 113),Z5986,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3800,Z6843,Z340⟩,⟨Z1209,Z4660,(R Z7645 u88 88),Z1209⟩,⟨Z2046,Z5436,Z2046,Z2046⟩,⟨(R Z2782 u126 126),(R Z6148 u116 116),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z506,Z4080,Z6996,Z506⟩,⟨Z1411,Z4852,Z1411,Z1411⟩,⟨Z2218,(R (R Z5560 u39 39) u103 103),Z2218,Z2218⟩,⟨(R u124 Z2987 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4230,Z7249,(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5017 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z6476 u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z6486 u88 88),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4250,(R Z7259 u116 116),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),(R (R Z5031 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5732,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z164 u20 20),Z3591,(R Z6664 u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4510,(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1822,Z5215,Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z5998,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3821,(R Z6850 u116 116),(R Z350 u103 103)⟩,⟨Z1217,Z4691,(R Z7656 u88 88),Z1217⟩,⟨(R Z2053 u39 39),Z5448,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,Z6162,Z2787,Z2787⟩⟩,⟨⟨Z511,Z4087,(R Z7022 u116 116),Z511⟩,⟨Z1419,(R (R (R Z4860 u39 39) u100 100) u103 103),Z1419,Z1419⟩,⟨Z2224,Z5568,Z2224,Z2224⟩,⟨Z3018,(R (R Z6318 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z6538,(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R (R Z4340 u39 39) u103 103),(R (R Z7297 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5069,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5763 u39 39) u100 100) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z6741,(R u65 Z227 65)⟩,⟨Z1098,Z4534,(R (R Z7445 u16 16) u80 80),Z1098⟩,⟨Z1838,(R (R Z5250 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6046,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,Z6891,(R Z377 u16 16)⟩,⟨Z1309,Z4744,Z7734,Z1309⟩,⟨(R u109 Z2128 109),Z5475,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6198,Z2840,Z2840⟩⟩,⟨⟨Z546,Z4134,(R (R (R Z7076 u16 16) u80 80) u116 116),Z546⟩,⟨(R u124 Z1452 124),Z4900,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2244,Z5604,Z2244,Z2244⟩,⟨(R u124 Z3081 124),Z6358,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z6574,(R u65 Z68 65)⟩,⟨Z883,Z4402,Z7344,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5130 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z5818 u39 39) u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z277,Z3710,(R (R (R Z6781 u16 16) u80 80) u88 88),Z277⟩,⟨(R Z1144 u88 88),(R Z4568 u100 100),(R (R Z7463 u16 16) u80 80),(R Z1144 u88 88)⟩,⟨Z1948,(R Z5276 u100 100),Z1948,Z1948⟩,⟨(R Z2649 u60 60),(R Z6080 u116 116),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,(R (R Z6938 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1354,Z4775,(R Z7770 u116 116),Z1354⟩,⟨Z2171,Z5510,Z2171,Z2171⟩,⟨(R u64 Z2857 64),Z6244,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z569,Z4166,Z7154,Z569⟩,⟨(R u93 Z1485 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R (R Z5655 u39 39) u103 103),Z2275,Z2275⟩,⟨(R u64 Z3216 64),Z6414,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,Z6614,(R u65 Z115 65)⟩,⟨(R Z959 u20 20),Z4442,(R Z7383 u116 116),(R Z959 u20 20)⟩,⟨(R Z1760 u100 100),Z5161,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2508 113),Z5954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3756,(R Z6822 u88 88),Z298⟩,⟨Z1190,(R (R Z4630 u39 39) u103 103),(R Z7552 u116 116),Z1190⟩,⟨Z1972,Z5309,Z1972,Z1972⟩,⟨(R u62 Z2748 62),Z6120,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z492,Z4050,Z6966,Z492⟩,⟨Z1383,Z4819,(R Z7806 u116 116),Z1383⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6284,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4210,(R (R Z7195 u16 16) u80 80),Z599⟩,⟨(R u29 Z1501 29),Z4991,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3284 64),(R Z6454 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z6498,(R u65 Z23 65)⟩,⟨Z671,Z4316,(R Z7266 u116 116),Z671⟩,⟨(R u29 Z1556 29),Z5038,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z5738,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z172,Z3613,Z6678,Z172⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4519,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1826,Z5224,Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3843,Z6856,Z354⟩,⟨(R Z1227 u20 20),Z4706,(R Z7663 u88 88),(R Z1227 u20 20)⟩,⟨Z2072,Z5457,Z2072,Z2072⟩,⟨Z2815,(R (R Z6174 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z518,Z4094,(R (R Z7053 u16 16) u80 80),Z518⟩,⟨Z1440,(R Z4867 u100 100),Z1440,Z1440⟩,⟨Z2231,Z5576,Z2231,Z2231⟩,⟨(R u124 Z3029 124),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z6546 u116 116),(R u1 Z40 1)⟩,⟨Z768,Z4352,(R (R (R Z7301 u16 16) u80 80) u116 116),Z768⟩,⟨(R u93 Z1594 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),(R Z5770 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z244,Z3652,Z6755,Z244⟩,⟨Z1114,Z4550,(R (R Z7449 u16 16) u80 80),Z1114⟩,⟨(R u109 Z1906 109),(R Z5258 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R Z6056 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z383,Z3879,(R (R Z6902 u16 16) u80 80),Z383⟩,⟨Z1323,Z4753,Z7738,Z1323⟩,⟨Z2151,(R (R Z5483 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2844,Z6206,Z2844,Z2844⟩⟩,⟨⟨Z555,Z4143,(R Z7108 u88 88),Z555⟩,⟨(R u84 Z1456 84),(R (R Z4913 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2251,Z5618,Z2251,Z2251⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6374,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z6582,Z87⟩,⟨(R u84 Z920 84),Z4417,Z7353,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5139,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5827 u39 39) u103 103),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z285,Z3716,(R (R Z6785 u16 16) u80 80),Z285⟩,⟨Z1148,(R (R Z4591 u39 39) u103 103),(R (R Z7470 u16 16) u80 80),Z1148⟩,⟨Z1954,(R (R Z5285 u39 39) u103 103),Z1954,Z1954⟩,⟨(R (R Z2653 u20 20) u60 60),Z6088,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4018 u39 39) u103 103),(R (R Z6942 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1358,Z4800,Z7774,Z1358⟩,⟨Z2177,Z5521,Z2177,Z2177⟩,⟨Z2869,Z6254,Z2869,Z2869⟩⟩,⟨⟨Z579,Z4174,Z7177,Z579⟩,⟨(R u93 Z1489 93),Z4968,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2284 124),Z5659,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3258 u128 128),Z6422,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z6624,(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z4452,(R (R Z7401 u16 16) u80 80),(R u84 Z968 84)⟩,⟨Z1765,(R (R Z5168 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z5964,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3767,Z6830,Z321⟩,⟨(R Z1196 u88 88),(R (R Z4635 u39 39) u103 103),Z7613,(R Z1196 u88 88)⟩,⟨Z1976,(R (R Z5423 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2763,Z6132,Z2763,Z2763⟩⟩,⟨⟨Z499,Z4066,(R Z6975 u88 88),Z499⟩,⟨Z1396,(R Z4828 u100 100),Z7824,Z1396⟩,⟨Z2210,(R Z5546 u100 100),Z2210,Z2210⟩,⟨(R u62 Z2952 62),(R (R Z6300 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z606,(R Z4216 u100 100),(R (R Z7200 u16 16) u80 80),Z606⟩,⟨(R u29 Z1505 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z5708 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z6462 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z6508,(R u65 Z27 65)⟩,⟨Z717,Z4328,Z7273,Z717⟩,⟨(R u29 Z1566 29),Z5047,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z5746,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3617,Z6696,(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),(R (R Z4524 u39 39) u103 103),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u93 Z1070 93)⟩,⟨Z1830,Z5230,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6030,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z3854,Z6861,Z360⟩,⟨(R u93 Z1281 93),Z4733,(R Z7671 u88 88),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5464 u100 100),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2822,Z6182,Z2822,Z2822⟩⟩,⟨⟨Z531,Z4107,(R (R Z7068 u16 16) u80 80),Z531⟩,⟨(R u84 Z1444 84),(R (R Z4877 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2236,Z5587,Z2236,Z2236⟩,⟨(R u124 Z3033 124),(R (R Z6336 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z6554,(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4378,(R (R Z7305 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u64 Z1624 64),Z5109,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2420 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z262,Z3672,(R (R Z6764 u16 16) u80 80),Z262⟩,⟨Z1120,(R Z4556 u100 100),(R (R Z7454 u16 16) u80 80),Z1120⟩,⟨Z1930,Z5262,Z1930,Z1930⟩,⟨(R u49 Z2591 49),Z6064,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3978,Z6922,(R Z401 u80 80)⟩,⟨Z1330,(R (R Z4760 u39 39) u103 103),Z7745,Z1330⟩,⟨Z2158,Z5490,Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z6218,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z560,(R Z4151 u100 100),(R Z7131 u116 116),Z560⟩,⟨(R u29 Z1469 29),Z4924,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2260,(R (R Z5627 u39 39) u103 103),Z2260,Z2260⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6386,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,Z6592,(R u1 Z91 1)⟩,⟨(R u84 Z924 84),Z4426,Z7357,(R u84 Z924 84)⟩,⟨Z1712,Z5143,Z1712,Z1712⟩,⟨(R u49 Z2495 49),Z5838,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z289,Z3724,(R (R Z6789 u16 16) u80 80),Z289⟩,⟨Z1155,Z4596,(R (R (R Z7476 u16 16) u80 80) u116 116),Z1155⟩,⟨Z1961,(R (R Z5291 u39 39) u103 103),Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z6096,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4023,Z6950,Z471⟩,⟨Z1364,(R (R Z4805 u39 39) u103 103),(R Z7782 u116 116),Z1364⟩,⟨Z2182,Z5527,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),Z6262,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4194,Z7185,(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),Z4974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z5675,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,Z6430,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,Z6638,(R u65 Z129 65)⟩,⟨(R u84 Z972 84),Z4470,(R (R Z7406 u16 16) u80 80),(R u84 Z972 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5183,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3795,Z6840,Z331⟩,⟨Z1203,Z4651,(R Z7634 u88 88),Z1203⟩,⟨Z2043,Z5431,Z2043,Z2043⟩,⟨Z2773,Z6140,Z2773,Z2773⟩⟩,⟨⟨Z503,Z4075,Z6992,Z503⟩,⟨Z1408,Z4845,Z1408,Z1408⟩,⟨Z2214,Z5553,Z2214,Z2214⟩,⟨(R u124 Z2975 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4223 u39 39) u103 103),Z7240,(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5008,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2323 109),(R Z5713 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R Z6470 u88 88) u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,Z6524,(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4334,Z7290,(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z5062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R Z5755 u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z194,Z3635,(R (R Z6733 u16 16) u80 80),Z194⟩,⟨(R u93 Z1083 93),Z4528,(R (R Z7437 u16 16) u80 80),(R u93 Z1083 93)⟩,⟨Z1834,Z5243,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6038,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z369,Z3866,(R Z6869 u116 116),Z369⟩,⟨(R u93 Z1293 93),Z4738,Z7688,(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z5468 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),Z6190,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z542,Z4120,(R (R Z7072 u16 16) u80 80),Z542⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4885,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2240,(R (R Z5600 u39 39) u103 103),Z2240,Z2240⟩,⟨Z3038,(R (R Z6344 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z6562,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4388,(R Z7314 u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5118,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2441 64),Z5803,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z270,Z3689,Z6772,Z270⟩,⟨Z1139,(R Z4562 u100 100),(R (R Z7458 u16 16) u80 80),Z1139⟩,⟨Z1943,(R Z5268 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6072,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3991,(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1347,Z4770,(R Z7754 u116 116),Z1347⟩,⟨Z2162,Z5498,Z2162,Z2162⟩,⟨Z2853,(R (R Z6234 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z564,(R (R Z4159 u39 39) u103 103),Z7147,Z564⟩,⟨(R u29 Z1475 29),Z4933,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2269,Z5633,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6404 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z6604,(R u1 Z101 1)⟩,⟨Z934,(R Z4432 u100 100),(R Z7371 u116 116),Z934⟩,⟨Z1737,(R Z5152 u100 100),Z1737,Z1737⟩,⟨(R u49 Z2503 49),Z5849,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z294,Z3735,Z6811,Z294⟩,⟨Z1167,Z4620,(R (R Z7484 u16 16) u80 80),Z1167⟩,⟨Z1967,Z5299,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z486,Z4034,(R Z6959 u88 88),Z486⟩,⟨Z1374,Z4815,Z7798,Z1374⟩,⟨Z2186,Z5535,Z2186,Z2186⟩,⟨(R u113 Z2921 113),(R Z6272 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4202,(R (R Z7191 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u93 Z1497 93),Z4980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2308 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3273 64),Z6440,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z150,Z3579,(R Z6656 u116 116),Z150⟩,⟨(R u84 Z1017 84),Z4487,(R (R Z7414 u16 16) u80 80),(R u84 Z1017 84)⟩,⟨(R Z1817 u103 103),Z5211,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2520 113),Z5990,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z343,Z3808,Z6844,Z343⟩,⟨Z1210,Z4670,(R (R Z7646 u88 88) u116 116),Z1210⟩,⟨Z2047,Z5437,Z2047,Z2047⟩,⟨Z2783,Z6150,Z2783,Z2783⟩⟩,⟨⟨Z507,(R Z4082 u100 100),Z7002,Z507⟩,⟨Z1412,Z4854,Z1412,Z1412⟩,⟨Z2219,(R (R Z5561 u39 39) u103 103),Z2219,Z2219⟩,⟨(R u124 Z2988 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4231,Z7250,(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5020 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R Z6478 u88 88),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36918 ok36918)
