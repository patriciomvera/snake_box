import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044899) (lf 57349) (lf 57349)) (node (lf 7046832137) (lf 936833943771676680) (lf 7046832137) (lf 7046832137)) (node (lf 119310502109321) (lf 7305586267904576503816) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107241) (lf 9002758795676143108132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268778631) (lf 963880281889751112) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 10403086356) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 891787501600555016) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720445434923434046) (lf 1107986671322202160) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 117110136316053) (lf 918844286823890990) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 882795697320525860) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 90170020102166) (lf 942183) (lf 942183)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 972878684850667656) (lf 9372026958916594040896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 138001058365496) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 130853024677926) (lf 132506789388489) (lf 132506789388489)) (lf 89620802142238))) (node (node (node (lf 1335435) (lf 900805697582202904) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 698139315498287116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 135249057988616) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662549) (lf 9002893903664964468772) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537246859) (lf 7379517371482252951582) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 747682760361295894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 9003074032256896827400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 1107994367903711280) (lf 3326211) (lf 3326211))) (node (node (lf 47832447049751) (lf 954868686198931508) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 1130512369261789222) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 747680004737122326) (lf 1876069) (lf 1876069)) (node (lf 3162467) (lf 8707800060372300988486) (lf 3162467) (lf 3162467))) (node (node (lf 999886538786652302) (lf 14362968150) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 972886381565771846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873069) (lf 108863999754296) (lf 132507057873069) (lf 132507057873069)) (lf 783720904101576748))) (node (node (node (lf 10000375941) (lf 1008906382290108440) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 972862741059141644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 882780298319101960) (lf 14027432137) (lf 14027432137)) (node (lf 17114783959) (lf 828753594659766310) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745222795) (lf 131951999451166) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1130534358420930582) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 8781325797102559870990) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 127551939608624) (lf 3326231) (lf 3326231))) (node (node (lf 118209782145159) (lf 1008911881861595190) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 138001057775664) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1107967979624464406) (lf 16443547845) (lf 16443547845)) (node (lf 3195253) (lf 8781695128555888640080) (lf 3195253) (lf 3195253))) (node (node (lf 1026919682631049378) (lf 139652339056726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1130538760359821392) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090799) (lf 118760544075846) (lf 132507192090799) (lf 132507192090799)) (lf 123156980588590))) (node (node (node (lf 4764917767) (lf 8855401009271242670104) (lf 4764917767) (lf 4764917767)) (node (lf 7583703087) (lf 828747553117241358) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 828737106817253384) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443449529) (lf 8560262118987189125158) (lf 16443449529) (lf 16443449529))) (node (node (lf 1543675923) (lf 116561924161580) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 14496784472) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 972855590743572494) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 891813889879621688) (lf 3424567) (lf 3424567))) (node (node (lf 48932092846101) (lf 13691781184) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 138005219033136) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (node (lf 3359103) (lf 1071986462277091436) (lf 3359103) (lf 3359103))) (node (node (lf 2617548809) (lf 1130484879457419272) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 1130534364192292972) (lf 57729796874249) (lf 57729796874249)) (node (lf 70926084202601) (lf 14496563288) (lf 70926084202601) (lf 70926084202601)) (lf 112163609403464)))) (node (node (node (node (lf 286727) (lf 117661972586582) (lf 286727) (lf 286727)) (node (lf 3154485291) (lf 1044920334828765192) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 90169080578056) (lf 128107132035209) (lf 128107132035209)) (node (lf 1085498367919587536) (lf 1044925280483147812) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 110511187370117) (lf 15034056860) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517816152213) (lf 137998641790996) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 9002947931467330224136) (lf 122610110881991) (lf 122610110881991)) (node (lf 1148555360443547838) (lf 972885277557686320) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117110136283269) (lf 116561924177966) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 1044925283906158628) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 114359276273686) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 936856483223175236) (lf 3260743) (lf 3260743))) (node (node (lf 1269907) (lf 1080976074177642568) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 1130517868833275972) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 12348489776) (lf 1925227) (lf 1925227)) (lf 105564056289344))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 16845471756) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 6789140484234552836104) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 8707755005684329529380) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537246853) (lf 8855256897381701435422) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 828747553654112278) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205854838808) (lf 118756651761676) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3211529) (lf 1062963868517138480) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 954873084245508148) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 1044926383417786406) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 7969741119849947774998) (lf 7852630117) (lf 7852630117)) (node (lf 3211625) (lf 8707836089169320017990) (lf 3211625) (lf 3211625))) (node (node (lf 303139) (lf 117661972922454) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 1130533262130511942) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132507057627309) (lf 129754720993336) (lf 132507057627309) (lf 132507057627309)) (lf 112161730093100))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 1062934733606715404) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353737) (lf 1044909887320358920) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577650871) (lf 1044926379994775590) (lf 16577650871) (lf 16577650871))) (node (node (lf 783713206178758790) (lf 9372026940224896368670) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 11141341222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 118756785979406) (lf 14564270233) (lf 14564270233)) (node (lf 3490079) (lf 134149009473584) (lf 3490079) (lf 3490079))) (node (node (lf 7896026202252887867526) (lf 9371846809433940754486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 138002668585008) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 7674728322658879438870) (lf 7449944167) (lf 7449944167)) (node (lf 3211639) (lf 1062963869859545168) (lf 3211639) (lf 3211639))) (node (node (lf 1368103) (lf 123159665344598) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1130534362850115672) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485231) (lf 135253218738246) (lf 140203773485231) (lf 140203773485231)) (lf 123157383241780))) (node (node (node (lf 11208302727) (lf 11544002604) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 891797947900542990) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771141) (lf 8560172030501967134728) (lf 134704738771141) (lf 134704738771141)) (node (lf 135256306548920) (lf 972868787567788070) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 15838961772) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 7969669061156398088212) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 8707836081472738623544) (lf 3391803) (lf 3391803))) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (node (lf 70922862534705) (lf 1130511270958104632) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911015) (lf 118758262374436) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 7046832167) (lf 16845438984) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147973) (lf 1130538762373087342) (lf 128106595147973) (lf 128106595147973)) (node (lf 70926084202545) (lf 15570305128) (lf 70926084202545) (lf 70926084202545)) (lf 116561655652424)))) (node (node (node (node (lf 1204357) (lf 1080981569252753494) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1130534357481406472) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 107761266884616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506990739664) (lf 90168543805476) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1006739467) (lf 15034122396) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1130522263658627092) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 8707836055084459556872) (lf 135804653068487) (lf 135804653068487)) (node (lf 8658083905) (lf 1098986069003108400) (lf 8658083905) (lf 8658083905))) (node (node (lf 7822230218758660702340) (lf 15033810990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056383) (lf 90170356400164) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 135249997512726) (lf 1990887) (lf 1990887)) (node (lf 3211601) (lf 8707908145663846449220) (lf 3211601) (lf 3211601))) (node (node (lf 103364630364308) (lf 139651399532616) (lf 103364630364308) (lf 103364630364308)) (node (lf 11953940559313576148996) (lf 1130531062973005892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 14496235568) (lf 16040943819) (lf 16040943819)) (lf 15033720988))) (node (node (node (lf 4630618117) (lf 1008901984243531800) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 85221546786828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 9002749773083725561864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826975260759) (lf 8707836070477622345764) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758603405) (lf 8855301933377975222302) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 1130512368188047382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764505) (lf 738667313292935180) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244301) (lf 1062968266563715120) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834823) (lf 123158993993780) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 1071947981182058534) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 747680010105831446) (lf 6778560549) (lf 6778560549)) (node (lf 3244397) (lf 1044943973791891526) (lf 3244397) (lf 3244397))) (node (node (lf 1400995) (lf 1144031966787518550) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1107994370387132486) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080994218401956012) (lf 114362363281476) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 963864889196724268))) (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 698140415144149006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080987069898653896) (lf 74775381016584) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577896681) (lf 7969822193439333613606) (lf 16577896681) (lf 16577896681))) (node (node (lf 14026907785) (lf 1008905284120641580) (lf 14026907785) (lf 14026907785)) (node (lf 9076653868811560468630) (lf 12349300792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 6789140487533087719438) (lf 2056415) (lf 2056415)) (node (lf 3457321) (lf 7969876246530466807864) (lf 3457321) (lf 3457321))) (node (node (lf 13745439023113) (lf 15033876534) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 138004279394352) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 8560181045397803286550) (lf 7986864231) (lf 7986864231)) (node (lf 3342711) (lf 8781695132953935151192) (lf 3342711) (lf 3342711))) (node (node (lf 127005875364007) (lf 1080987070233444438) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1130533264412213352) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144046262788374702) (lf 129756331606096) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 123157517459510))) (node (node (node (lf 13355835527) (lf 1080962877085319220) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 1044920335231418382) (lf 12148170899) (lf 12148170899)) (node (lf 972894631594852500) (lf 9076680864566774104072) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 1098969577134391334) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 1008923975818592300) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 16375832692) (lf 12416639129) (lf 12416639129)) (node (lf 123709958062288) (lf 118757188632596) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193))) (node (node (lf 101715094446217) (lf 123159530963008) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705601584) (lf 972878684984377400) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841)) (lf 774708756306296856)) (node (node (lf 3825606693) (lf 85221278351368) (lf 3825606693) (lf 3825606693)) (node (lf 114912455614601) (lf 81372987424776) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722695729) (lf 135255903092846) (lf 62129722695729) (lf 62129722695729)) (lf 1671331)))) (node (node (node (node (lf 1204359) (lf 131956429316208) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1130538755527983112) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 127552476479496) (lf 13758980235) (lf 13758980235)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 1008900885134540830) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 137998642446356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 8707908112678497615880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 1044943972181000240) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 1080987067549089838) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 1130504672680280102) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 7969732112650693017622) (lf 1925315) (lf 1925315)) (node (lf 3293529) (lf 1062957272789778500) (lf 3293529) (lf 3293529))) (node (node (lf 157234323775502) (lf 1008923977697640520) (lf 157234323775502) (lf 157234323775502)) (node (lf 117111478853765) (lf 1130538759554515012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 16375513136) (lf 1941613) (lf 1941613)) (lf 819744752982736926))) (node (node (node (lf 9463472261) (lf 8855247886883911794712) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 882790748511567884) (lf 26941189316623) (lf 26941189316623)) (node (lf 184725470322760) (lf 7969741112153366380552) (lf 184725470322760) (lf 184725470322760)) (node (lf 17114783987) (lf 1044925282094219300) (lf 17114783987) (lf 17114783987))) (node (node (lf 7527046286980775231620) (lf 963882481047224350) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 1044920335768289302) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441666201) (lf 6051198666989325418510) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195157) (lf 118755846455344) (lf 3195157) (lf 3195157))) (node (node (lf 118209782145171) (lf 1080980470881976372) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 1130538757541249062) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 1044917583901753366) (lf 15638241445) (lf 15638241445)) (node (lf 3244399) (lf 1098987169320435782) (lf 3244399) (lf 3244399))) (node (node (lf 88255274414894044026257412) (lf 16107864176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 1130522267685158992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826572574767) (lf 130855037943876) (lf 69826572574767) (lf 69826572574767)) (lf 1144008874291871788))) (node (node (node (lf 1543626759) (lf 963886878691082264) (lf 1543626759) (lf 1543626759)) (node (lf 3288719405) (lf 747682759824424974) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 7969822176946659196936) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 8560172046994641551398) (lf 16577798329) (lf 16577798329))) (node (node (lf 13959807116) (lf 918844286689673260) (lf 13959807116) (lf 13959807116)) (node (lf 31339772813337) (lf 13288824902) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 9002749776382260445198) (lf 1728667) (lf 1728667)) (node (lf 3457327) (lf 882806690624864312) (lf 3457327) (lf 3457327))) (node (node (lf 48929945346057) (lf 1144037462869262390) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114341567) (lf 138004682096688) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 9076770944255903072278) (lf 7986798631) (lf 7986798631)) (node (lf 3375485) (lf 1071975467160813656) (lf 3375485) (lf 3375485))) (node (node (lf 1035927981061849222) (lf 698134917183275016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 1130537662458789992) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856946281) (lf 127557845188696) (lf 62129856946281) (lf 62129856946281)) (lf 116561320345664))) (node (node (node (lf 7305658333200028598407) (lf 963875883843240000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 1130534357884059662) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 8560181037701221892104) (lf 1761367) (lf 1761367)) (node (lf 1711438234930479164) (lf 972878680487821360) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 117110136283283) (lf 1008906383766503470) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 2056320) (lf 12953526425) (lf 12953526425)) (node (lf 15101264080) (lf 81372450783252) (lf 15101264080) (lf 15101264080)) (node (lf 3195205) (lf 8781541999571487998020) (lf 3195205) (lf 3195205))) (node (node (lf 828746454143238280) (lf 8855401031261475225664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953567420) (lf 1071957876786708536) (lf 12953567420) (lf 12953567420)) (node (lf 16175145191) (lf 107763280150566) (lf 16175145191) (lf 16175145191)) (lf 116559172534296)) (node (node (lf 7046897701) (lf 882790748243132424) (lf 7046897701) (lf 7046897701)) (node (lf 119311039013061) (lf 82472499068936) (lf 119311039013061) (lf 119311039013061)) (node (lf 70926084153425) (lf 747687701318516772) (lf 70926084153425) (lf 70926084153425)) (lf 1736867))))) (node (node (node (node (node (lf 90117) (lf 16107462768) (lf 90117) (lf 90117)) (node (lf 7046897673) (lf 1130517864806744072) (lf 7046897673) (lf 7046897673)) (node (lf 128106595131529) (lf 7674521149379438624776) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107217) (lf 747687706687225892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13490004103) (lf 1080973872201597000) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 16845537300) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 7969930263337716285448) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 101163660148784) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626117) (lf 109962840309806) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 891802896575283236) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 101165136543766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 8707800059272789360708) (lf 3162439) (lf 3162439))) (node (node (lf 972878684850651272) (lf 13691846728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1614019) (lf 891820488761327684) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 134151559610406) (lf 15638241481) (lf 15638241481)) (lf 94568940011564))) (node (node (node (lf 1597579) (lf 10470227992) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 1130484879725854732) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 9127854088) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662517) (lf 882795695508586532) (lf 16443662517) (lf 16443662517))) (node (node (lf 11610988683) (lf 918834390145351710) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 1130494776001740822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 108860241657904) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 1008911881727377460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 1130517866820010022) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 6789149499130388987926) (lf 7315726437) (lf 7315726437)) (node (lf 3195235) (lf 9002947965552190685254) (lf 3195235) (lf 3195235))) (node (node (lf 999903581552459926) (lf 1835212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 1130522267014070342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307900154029) (lf 114361557975096) (lf 130307900154029) (lf 130307900154029)) (lf 810742501865848876))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 1130522263121756172) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 891787497708060680) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783927) (lf 882796790993518630) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671480967) (lf 139648580960286) (lf 10671480967) (lf 10671480967)) (node (lf 105015642742935) (lf 1130537656955863062) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 90169483231246) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 1071986461069115440) (lf 3424537) (lf 3424537))) (node (node (lf 6715326495144419672198) (lf 8855301946572114755638) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 138001863180336) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 82471962411030) (lf 16443547813) (lf 16443547813)) (node (lf 3277173) (lf 9076843033735778336848) (lf 3277173) (lf 3277173))) (node (node (lf 1026915284114751620) (lf 16107962480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1044953871208480856) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 127556637229126) (lf 140203907735783) (lf 140203907735783)) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 1080987066072694808) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 1130504671069667342) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530389) (lf 7305793433487435923464) (lf 119311307530389) (lf 119311307530389)) (node (lf 15638143161) (lf 8707836071577133973542) (lf 15638143161) (lf 15638143161))) (node (node (lf 10134659219) (lf 963882481986748460) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 16846094424) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114603743) (lf 8781623034677966864398) (lf 17114603743) (lf 17114603743)) (node (lf 3473719) (lf 7969930289725995352120) (lf 3473719) (lf 3473719))) (node (node (lf 48932092846089) (lf 963882483328925760) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325167) (lf 10402922544) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 7046750245) (lf 698140414741495816) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 1130537662727225452) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913489) (lf 129757942218856) (lf 62129856913489) (lf 62129856913489)) (lf 13422362659)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661972848726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1130531058946473992) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 91268592222216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1085498367919587536) (lf 1062939679261065252) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13490135177) (lf 1835164) (lf 13490135177) (lf 13490135177)) (node (lf 103916265447589) (lf 1130504671472320532) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9076734907762302648328) (lf 135804250415303) (lf 135804250415303)) (node (lf 1148555359906676926) (lf 1044942872669356080) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6641530511650192507012) (lf 123158993944622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 1062939682415673380) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 118757322850326) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 8560262135479863541828) (lf 3293511) (lf 3293511))) (node (node (lf 1269899) (lf 117661166649416) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 972885282054144068) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 13153894448) (lf 7449976939) (lf 7449976939)) (lf 1335452))) (node (node (node (lf 1409359877) (lf 7895981166252251250712) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 738675560435449868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027697860) (lf 7969732104954111623176) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443416757) (lf 9076689887159191650340) (lf 16443416757) (lf 16443416757))) (node (node (lf 11610988677) (lf 9371765731446508404766) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 1130504671606538262) (lf 65424767508503) (lf 65424767508503)) (node (lf 189121973256216) (lf 129751768203276) (lf 189121973256216) (lf 189121973256216)) (node (lf 3326217) (lf 1071971067906097200) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301511) (lf 7896107282434980642868) (lf 87421443301511) (lf 87421443301511)) (node (lf 499765) (lf 1130531060959739942) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 8707610882799672016918) (lf 7315693637) (lf 7315693637)) (node (lf 3228009) (lf 8781623065464292442182) (lf 3228009) (lf 3228009))) (node (node (lf 319523) (lf 15034122444) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 1071965573368102982) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080994218402152652) (lf 135252279214136) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 112163273670700))) (node (node (node (lf 13221798021) (lf 954873082366459928) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1130533258238197772) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1062924286098276360) (lf 15101206729) (lf 15101206729)) (node (lf 135805995245751) (lf 1098969576328527910) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9597722761) (lf 95669054717996) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 16845684774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265118743802991411352) (lf 130851414065166) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3309861) (lf 135248521117744) (lf 3309861) (lf 3309861))) (node (node (lf 7896026205551489900678) (lf 963882482657837110) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341879) (lf 118757658394672) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 8560172038198548529174) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 1071971069114302544) (lf 3252619) (lf 3252619))) (node (node (lf 3691372583) (lf 1080981572541087830) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 1130537661385048152) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773452463) (lf 13288603718) (lf 140203773452463) (lf 140203773452463)) (lf 1080962877555081268))) (node (node (node (lf 13355786375) (lf 116559776546860) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 1130512367651176462) (lf 7583834161) (lf 7583834161)) (node (lf 119311307415701) (lf 8707745983091911983112) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019664322756792) (lf 8707908129171172032550) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7748434236364146507923) (lf 15033794604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 16846258284) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587295) (lf 90169885884436) (lf 17114587295) (lf 17114587295)) (node (lf 3440955) (lf 9002983986652628320312) (lf 3440955) (lf 3440955))) (node (node (lf 101715094462601) (lf 15033958464) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568176) (lf 891813891691561016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 3825524745) (lf 738675560167014408) (lf 3825524745) (lf 3825524745)) (node (lf 110514274869385) (lf 138004682244206) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856716849) (lf 130857722298476) (lf 62129856716849) (lf 62129856716849)) (lf 116561655914568)))) (node (node (node (node (lf 1335429) (lf 1080981571400237142) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 1098963530357309448) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 108860778528776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986913395) (lf 7969822192339821985828) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 131955623690352) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 1044920335634071572) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 8781623031379431981064) (lf 122609976533143) (lf 122609976533143)) (node (lf 70927023743041) (lf 107760730013744) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 7822230220957683957892) (lf 131953073193006) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 91269867372582) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 10067378198) (lf 1892547) (lf 1892547)) (node (lf 3244369) (lf 9076843027138708570180) (lf 3244369) (lf 3244369))) (node (node (lf 103364630364300) (lf 963886881912307784) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459221259480481796) (lf 1130533261996294212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 15570108464) (lf 16040943787) (lf 16040943787)) (lf 139648916750462))) (node (node (node (lf 2483200005) (lf 7084360455804573614104) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763625100) (lf 137998104920076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062963875027648652) (lf 738665114269679624) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826975031351) (lf 9002983975657512042532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758734477) (lf 9371810767442782191646) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 1130517865746268182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 972854491231944716) (lf 15101272279) (lf 15101272279)) (node (lf 3293453) (lf 1071975465952673840) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 1080976072835465268) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 1130534359494672422) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 828744798566744086) (lf 15906709733) (lf 15906709733)) (node (lf 3260781) (lf 8781713137456840015942) (lf 3260781) (lf 3260781))) (node (node (lf 1466531) (lf 131956429389936) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 1130538759688732742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1067481769849749676) (lf 118760409858116) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 123156846370860))) (node (node (node (lf 1543577607) (lf 15033630744) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 1130485979371716622) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 7231952413996934955016) (lf 14430150867) (lf 14430150867)) (node (lf 16577896665) (lf 8560118003799113007142) (lf 16577896665) (lf 16577896665))) (node (node (lf 9530605704) (lf 1008906383632285740) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 16845832248) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 7231862345302922264590) (lf 1826971) (lf 1826971)) (node (lf 3375405) (lf 8560172056890246201400) (lf 3375405) (lf 3375405))) (node (node (lf 31337759301653) (lf 139650191573046) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575607) (lf 129752774836272) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 7969930271034297679894) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 1044953869396541528) (lf 3449251) (lf 3449251))) (node (node (lf 819750800901554310) (lf 1144037465016746070) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 1071984265065775208) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144046262788341934) (lf 130855843250256) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 900825489529700416))) (node (node (node (lf 11208417415) (lf 123157517402166) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 1130531059349127182) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 882780302345797640) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056435) (lf 882806686598234160) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235091) (lf 1144037462198173740) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 16510050422) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958062288) (lf 129752305074196) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473729) (lf 7969885260326791331908) (lf 3473729) (lf 3473729))) (node (node (lf 119307280490633) (lf 1080980471687282752) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115624304824) (lf 1130522266074546232) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258185) (lf 11006902308) (lf 7047258185) (lf 7047258185)) (lf 810737553325326360)) (node (node (lf 3288637449) (lf 137997836484616) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906183) (lf 7231790284410349322248) (lf 128107668906183) (lf 128107668906183)) (node (lf 70926084186193) (lf 15972958318) (lf 70926084186193) (lf 70926084186193)) (lf 1671363)))) (node (node (node (node (lf 1335431) (lf 139653010448510) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 85221279006728) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 129751499767816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056519836713138) (lf 7969876235535350530084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 95668115193886) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424759972) (lf 10403102742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 8781695088973470040072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 1062958370958917680) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 1144037462332391470) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 882796796832153638) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 8707601875600417259542) (lf 1925283) (lf 1925283)) (node (lf 3342681) (lf 1071964472044535876) (lf 3342681) (lf 3342681))) (node (node (lf 1288063580368977934) (lf 8855401035659521736776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377247941) (lf 138001863671876) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194605) (lf 16509747248) (lf 7584194605) (lf 7584194605)) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 7084369463003828371480) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 891797947766325260) (lf 61026184060967) (lf 61026184060967)) (node (lf 184725470322760) (lf 8560036922513145774088) (lf 184725470322760) (lf 184725470322760)) (node (lf 16577880279) (lf 1062939680603734052) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 123158993813534) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1130531059885998102) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 6051207674188580175886) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 1062977062656868400) (lf 3277077) (lf 3277077))) (node (node (lf 100615985488007) (lf 1008923976355463220) (lf 100615985488007) (lf 100615985488007)) (node (lf 864795044384964764) (lf 91269868027942) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443613413) (lf 1062931982679670806) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 8560262142076933308496) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 17047388286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1130531063778312272) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332567834670) (lf 135253084520516) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 900815593925050414))) (node (node (node (lf 2617368583) (lf 123159530635288) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1130494775464869902) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (node (lf 16577667257) (lf 8707745999584586399782) (lf 16577667257) (lf 16577667257))) (node (node (lf 13959807112) (lf 109962706092076) (lf 13959807112) (lf 13959807112)) (node (lf 4362543159) (lf 16845946950) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 738668412804562958) (lf 2056395) (lf 2056395)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565))) (node (node (lf 48932092846103) (lf 109964048269376) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819292335) (lf 134150821412912) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 972859991474765846) (lf 6912794663) (lf 6912794663)) (node (lf 3391869) (lf 8781713156148537688168) (lf 3391869) (lf 3391869))) (node (node (lf 8486322024707295297670) (lf 698136016694919176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1108013062084804712) (lf 57729259970569) (lf 57729259970569)) (node (lf 70926084202605) (lf 129756868477016) (lf 70926084202605) (lf 70926084202605)) (lf 123158188548160))) (node (node (node (lf 1122313) (lf 123158188490816) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1130537656418992142) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 8707754990291166740488) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 1044936275599491120) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657349) (lf 8855256906177794457646) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 747687708499165220) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 7674674278363839266836) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973))) (node (node (lf 972861642219094152) (lf 9371909865326282195008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953567416) (lf 1130534360702631992) (lf 12953567416) (lf 12953567416)) (node (lf 132506789404873) (lf 114360350015526) (lf 132506789404873) (lf 132506789404873)) (lf 116561320017944)) (node (node (lf 7046733833) (lf 1130511267736879112) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035269) (lf 6124994647185017716744) (lf 128107132035269) (lf 128107132035269)) (node (lf 70926084153393) (lf 6789149506826970382372) (lf 70926084153393) (lf 70926084153393)) (lf 14362632278))))) (node (node (node (node (node (lf 90119) (lf 17046986878) (lf 90119) (lf 90119)) (node (lf 10920940896786848202760) (lf 972862740790706184) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128107668971721) (lf 8559964864919107715080) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192074449) (lf 828752495148138532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268778629) (lf 1671324) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337380) (lf 747682760227078164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415315) (lf 8560226073697495678984) (lf 135804250415315) (lf 135804250415315)) (node (lf 1148555360443678942) (lf 891820483057057840) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117108525670533) (lf 8855337970971087274030) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 1130512369127571492) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 107762206408726) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 9002947964452679057476) (lf 3211591) (lf 3211591))) (node (node (lf 1286299) (lf 116561924390984) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 1130512371275055172) (lf 1630403) (lf 1630403)) (node (lf 16175145161) (lf 135251071254566) (lf 16175145161) (lf 16175145161)) (lf 95668451639342))) (node (node (node (lf 1335443) (lf 7379409281792660979736) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 698140415009931276) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (node (lf 134706483601589) (lf 7969885242734605287460) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13758472331) (lf 100066161770526) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 85222217875478) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 90169349013516) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 972891874627551280) (lf 3547567) (lf 3547567))) (node (node (lf 87421443301523) (lf 8855301945472603127860) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 972868789379727398) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 7305658333195195957270) (lf 7852597349) (lf 7852597349)) (node (lf 3342691) (lf 936857582734803014) (lf 3342691) (lf 3342691))) (node (node (lf 999903581552459918) (lf 16107798640) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 1044943975603830854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823949) (lf 118759604551736) (lf 132507057823949) (lf 132507057823949)) (lf 819749701120606252))) (node (node (node (lf 13221601413) (lf 1008911879848329240) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 1044920335097200652) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206733) (lf 936823494652854280) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 891803990382477350) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1008923974879068190) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 1107970730551590934) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 91268994875406) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 129750962896944) (lf 3359007) (lf 3359007))) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523358271) (lf 108862053597232) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 7674674279463350894614) (lf 15369543845) (lf 15369543845)) (node (lf 3309941) (lf 1044949471350030416) (lf 3309941) (lf 3309941))) (node (node (lf 1026919682161262724) (lf 17047486590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 1130531064315183192) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058031) (lf 129755660517446) (lf 132507192058031) (lf 132507192058031)) (lf 116560313475124))) (node (node (node (lf 9597689991) (lf 1144037460855996440) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 882790748645785614) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319301) (lf 7674728314962298044424) (lf 134704470319301) (lf 134704470319301)) (node (lf 135256306680024) (lf 8781623047872106397734) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14161191059) (lf 123158993928236) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 15570526312) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 82473304375316) (lf 15101321375) (lf 15101321375)) (node (lf 3506487) (lf 8560226100085774745656) (lf 3506487) (lf 3506487))) (node (node (lf 10330573028832560988168) (lf 123158994092096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 16845373488) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527)) (lf 3441023)) (node (node (lf 3825606695) (lf 1130485978969063432) (lf 3825606695) (lf 3825606695)) (node (lf 114912455614661) (lf 138004548026476) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856913457) (lf 130857453863016) (lf 62129856913457) (lf 62129856913457)) (lf 13423108168)))) (node (node (node (node (lf 1106053) (lf 15034122403) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 1130533257969762312) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 9127198728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507124990160) (lf 1098968476816900132) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 900803497552822404) (lf 16107405424) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973625493) (lf 891797948303196180) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 936823497874341896) (lf 119311441649815) (lf 119311441649815)) (node (lf 9408965512754617893054) (lf 1062957271447273520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822122132367603810436) (lf 14228504622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 1071946881670430756) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 127553416003606) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 8707836088069808390212) (lf 3342663) (lf 3342663))) (node (node (lf 103914386137229) (lf 15034024008) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221259681833026) (lf 1130522266879852612) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040960235) (lf 13288128560) (lf 16040960235) (lf 16040960235)) (lf 1597596))) (node (node (node (lf 4630585349) (lf 1008900884731887640) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 747682759690207244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 936861435992506508) (lf 8560027915313891016712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1103514964915290292) (lf 891802894763343908) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13758472325) (lf 105563719991326) (lf 13758472325) (lf 13758472325)) (node (lf 65424633159703) (lf 1130511268676403222) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 135249326424076) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 114357799878704) (lf 3178765) (lf 3178765))) (node (node (lf 100615985504407) (lf 8855337974269622157364) (lf 100615985504407) (lf 100615985504407)) (node (lf 499757) (lf 1062940781927301158) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 8781397859094644441110) (lf 7852564549) (lf 7852564549)) (node (lf 3309929) (lf 8707908146763358076998) (lf 3309929) (lf 3309929))) (node (node (lf 1351843) (lf 131955624083568) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 1130534361642156102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080994218402152620) (lf 12349079608) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 11544059948))) (node (node (node (lf 7231862348606289805445) (lf 8855337958876459368472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1130534357749841932) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948553) (lf 1071931485487235080) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 1107976775717486630) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14026924173) (lf 1008901985585709100) (lf 14026924173) (lf 14026924173)) (node (lf 9076626847213796245654) (lf 1269808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 135249460641806) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 7305793459875714990136) (lf 3162407) (lf 3162407))) (node (node (lf 7896026205551422750854) (lf 123158994010166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 138003205521456) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 8707745990788493377558) (lf 7047274567) (lf 7047274567)) (node (lf 3277175) (lf 1098992666878574672) (lf 3277175) (lf 3277175))) (node (node (lf 88859811120685952352403462) (lf 131956429455472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1130538760896692312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144046262788374758) (lf 118761215164496) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 864791194952532022))) (node (node (node (lf 10134610055) (lf 123156846313516) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 1130517865209397262) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 8781532959386884407304) (lf 134704470204565) (lf 134704470204565)) (node (lf 135255501242552) (lf 1044926381605847078) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10182836929063844724740) (lf 131952938975276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 15973179502) (lf 12416639157) (lf 12416639157)) (node (lf 1144037465621446814) (lf 9932505108) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3350935) (lf 972878683172438072) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 131954281152576) (lf 119307280507017) (lf 119307280507017)) (node (lf 96718788228421268288241712) (lf 1130512370469748792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927)) (lf 131954482479139)) (node (node (lf 7046897703) (lf 747682759421771784) (lf 7046897703) (lf 7046897703)) (node (lf 119311039013063) (lf 138005084897396) (lf 119311039013063) (lf 119311039013063)) (node (lf 70926084186217) (lf 135255768875116) (lf 70926084186217) (lf 70926084186217)) (lf 1080973874818842696)))) (node (node (node (node (lf 1597573) (lf 1144031966183538774) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1130537656016338952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 114358336749576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 123159664885846) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 1130531059751780372) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 9002983960264349253640) (lf 135804116066455) (lf 135804116066455)) (node (lf 8657969217) (lf 936857579513495600) (lf 8657969217) (lf 8657969217))) (node (node (lf 7822230220957885309060) (lf 963886880167477294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466523) (lf 137999849750566) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 738672805482364950) (lf 1892515) (lf 1892515)) (node (lf 3211609) (lf 1044942874280263748) (lf 3211609) (lf 3211609))) (node (node (lf 846763051944411276) (lf 1080980472224153672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747322053) (lf 1130534361507938372) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772246187) (lf 15838576688) (lf 15772246187) (lf 15772246187)) (lf 774708756708950046))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 828747552983023628) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 747672308155727880) (lf 1712209) (lf 1712209)) (node (lf 13798732086116386390102) (lf 9076770951952484466724) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 112710479093893) (lf 109961766567966) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 972862741730230294) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 8707836057283482812428) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211535) (lf 1098997064119550000) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1130537658029604902) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 891795194289455126) (lf 16443580645) (lf 16443580645)) (node (lf 3309933) (lf 1062958372301406278) (lf 3309933) (lf 3309933))) (node (node (lf 1351717) (lf 139653010784382) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 138001997889606) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080994217999302828) (lf 127556503011396) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080958479508570156))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 16845488142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 7305739390291907379208) (lf 16309199059) (lf 16309199059)) (node (lf 16577896633) (lf 828753599491670054) (lf 16577896633) (lf 16577896633))) (node (node (lf 114358739894408) (lf 918839888643096620) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 13154607172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 7305649321597894688782) (lf 1728715) (lf 1728715)) (node (lf 3391789) (lf 8707746009480191049784) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346069) (lf 1008923976489680950) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575599) (lf 138004547862576) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 8560226081394077073430) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 8781713147352444665944) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981531652258) (lf 9372026971011221946454) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 1130534363923857512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983726) (lf 135253889826896) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 12886179904) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 1130533258372415502) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 7674737322161552801800) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 891813885987192880) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626131) (lf 100067235512366) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 16846340214) (lf 12953526453) (lf 12953526453)) (node (lf 15101313240) (lf 135249863294996) (lf 15101313240) (lf 15101313240)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881))) (node (node (lf 119309428007061) (lf 1144030866470584384) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115624304824) (lf 1044936279022436408) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584161865) (lf 11140464678) (lf 7584161865) (lf 7584161865)) (lf 819744752580083736)) (node (node (lf 7046832165) (lf 828747552714588168) (lf 7046832165) (lf 7046832165)) (node (lf 119310502125705) (lf 7305577260705321746440) (lf 119310502125705) (lf 119310502125705)) (node (lf 70926084186161) (lf 135256305746036) (lf 70926084186161) (lf 70926084186161)) (lf 14228750499)))) (node (node (node (node (lf 1597575) (lf 1144046257687216240) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 137997837139976) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 130851011411976) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 1008901984646184990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 16845553686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 9076842994153359736840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 1071965570347876400) (lf 3285391) (lf 3285391))) (node (node (lf 47832447000599) (lf 7084369478396991160372) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056347) (lf 1130511269750145062) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 9076536757075279380502) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 105014031999119) (lf 1080987069293920328) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172896167502018) (lf 936857584546742342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429734148749317144620) (lf 1048624) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 116559172583454))) (node (node (node (lf 11074084997) (lf 7379517368183718068248) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 1130512367516958732) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556937) (lf 8707610875103090622472) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880247) (lf 1071946879858491428) (lf 16577880247) (lf 16577880247))) (node (node (lf 1215997189164187654) (lf 14228373534) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 1130533258909286422) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 6124994650483552600078) (lf 15101272277) (lf 15101272277)) (node (lf 3326229) (lf 1071984262045827120) (lf 3326229) (lf 3326229))) (node (node (lf 118208171532423) (lf 1144037462735044660) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 137999850405926) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1071939182068629526) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 8707836094666878156880) (lf 3309935) (lf 3309935))) (node (node (lf 125906229502117) (lf 15034138710) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 1130534362313244752) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666995246) (lf 13154385988) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 11678277678))) (node (node (node (lf 4764852231) (lf 1080980469002928152) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 85221681004558) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309182611) (lf 8707691939896383438856) (lf 16309182611) (lf 16309182611)) (node (lf 16443580633) (lf 891803994274971686) (lf 16443580633) (lf 16443580633))) (node (node (lf 13959790728) (lf 7896107278036934131756) (lf 13959790728) (lf 13959790728)) (node (lf 35737953558553) (lf 13959913552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 7969741115451901263886) (lf 1663131) (lf 1663131)) (node (lf 3359031) (lf 8707755016679445807160) (lf 3359031) (lf 3359031))) (node (node (lf 31337759285257) (lf 8855337980866691924032) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 138005084799024) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 1062977063999078504) (lf 3416479) (lf 3416479))) (node (node (lf 3288653861) (lf 1130481580922486792) (lf 3288653861) (lf 3288653861)) (node (lf 57730333810761) (lf 1130538761970434152) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856946257) (lf 130856380121176) (lf 62129856946257) (lf 62129856946257)) (lf 1080969474624847936))) (node (node (node (lf 4899151881) (lf 13423050824) (lf 4899151881) (lf 4899151881)) (node (lf 64324987412517) (lf 1107970730014720014) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (node (lf 70927023792239) (lf 1062950674377408560) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 99516339658901) (lf 1008911881324724270) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 90170355744804) (lf 417835) (lf 417835)) (node (lf 876645) (lf 7969930269934786052116) (lf 876645) (lf 876645)) (node (lf 3260741) (lf 891820486949388356) (lf 3260741) (lf 3260741))) (node (node (lf 972878684850667668) (lf 1080987068757049408) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953551032) (lf 1107986673805738040) (lf 12953551032) (lf 12953551032)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865)) (lf 123156242300952)) (node (node (lf 3825606665) (lf 891797947497889800) (lf 3825606665) (lf 3825606665)) (node (lf 114912455598217) (lf 675614714117668872) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454063665) (lf 7969741127546529169444) (lf 62129454063665) (lf 62129454063665)) (lf 1835171))))) (node (node (node (node (node (lf 155655) (lf 17047249022) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1130522262853320712) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 8707538817509052563464) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057856721) (lf 972867685371478052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13490004101) (lf 14228750492) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 85222083657748) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8707800026287440527368) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148555360443678910) (lf 936856480001851440) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136348821) (lf 9371846805035894243374) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 972867689868099620) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 108861718052886) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 9076734940747651481668) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 963882483865796680) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 936856485035114564) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 11141120038) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 100066498150454))) (node (node (node (lf 7158066364012550996100) (lf 1008893188150378520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 10403020812) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 738665108900970504) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547861) (lf 8560181053094384680996) (lf 16443547861) (lf 16443547861))) (node (node (lf 112710479093899) (lf 1008906382692761630) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 137998776008726) (lf 31339772698647) (lf 31339772698647)) (node (lf 189121973370952) (lf 9395634188) (lf 189121973370952) (lf 189121973370952)) (node (lf 3178761) (lf 1044949469739221040) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (node (lf 532541) (lf 1130522264866586662) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 7674593214670058078230) (lf 7047258181) (lf 7047258181)) (node (lf 3178857) (lf 8560262136579375169606) (lf 3178857) (lf 3178857))) (node (node (lf 8191210140077751713934) (lf 17047322750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1130531063107223622) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 127555697705016) (lf 132507057823917) (lf 132507057823917)) (lf 864785697394393132))) (node (node (node (lf 11074183301) (lf 8855301930079440338968) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 1130531059214909452) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 972852292208689160) (lf 16174948557) (lf 16174948557)) (node (lf 16577781943) (lf 972868784883105830) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745353871) (lf 1144037461258649630) (lf 11745353871) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 11007123492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 9529851918) (lf 15101272217) (lf 15101272217)) (node (lf 3440927) (lf 130850474541104) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551489900690) (lf 7896107283534492270646) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 138001997414448) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 7305793441184017317910) (lf 1892455) (lf 1892455)) (node (lf 3342709) (lf 8781713142954398154832) (lf 3342709) (lf 3342709))) (node (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1130533263338471512) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203907735727) (lf 130855172161606) (lf 140203907735727) (lf 140203907735727)) (lf 963869287243235380))) (node (node (node (lf 10134560903) (lf 123155906789406) (lf 10134560903) (lf 10134560903)) (node (lf 7583703085) (lf 1130511268139532302) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 7969876220142187741192) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306679992) (lf 9002983976757023670310) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12013723795) (lf 1080976072298594348) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 16846225512) (lf 4362543129) (lf 4362543129)) (node (lf 17114587351) (lf 7674521155976508391444) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 936849886153408568) (lf 3359035) (lf 3359035))) (node (node (lf 84122774184073) (lf 14228652096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 882806692436803640) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 114360215797796) (lf 16040911047) (lf 16040911047)) (lf 3473791)) (node (node (lf 3288653833) (lf 10402988040) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125765) (lf 1130537662861443182) (lf 119310502125765) (lf 119310502125765)) (node (lf 70926084202577) (lf 135255500439656) (lf 70926084202577) (lf 70926084202577)) (lf 13423370312)))) (node (node (node (node (lf 1138821) (lf 15034122435) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 1071941932593037320) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 101164197019656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507124957392) (lf 1107975676205858852) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1138699) (lf 117661972529238) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 1130512368053829652) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 8560262102494514708488) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658083953) (lf 1071964470836232240) (lf 8658083953) (lf 8658083953))) (node (node (lf 7822230220957885309074) (lf 117659421818926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564827) (lf 1107975678689460260) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 129752439291926) (lf 1925351) (lf 1925351)) (node (lf 3178833) (lf 8781623064364780814404) (lf 3178833) (lf 3178833))) (node (node (lf 86321998758028) (lf 131954818023496) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940559313576148996) (lf 1044942876092203076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 13959299120) (lf 15906726059) (lf 15906726059)) (lf 14228414620))) (node (node (node (lf 1409392645) (lf 95667712540696) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 1130494775330652172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697804) (lf 8707601867903835865096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 8560262117887677497380) (lf 2023543) (lf 2023543))) (node (node (lf 11611119757) (lf 1008911880250982430) (lf 11611119757) (lf 11611119757)) (node (lf 93694038668630720082395158) (lf 891797948437413910) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384981) (lf 7969732107153134878732) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 1044953867785797680) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 963882482523619380) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 1130533259983028262) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 9002758787979561713686) (lf 7852564517) (lf 7852564517)) (node (lf 3195245) (lf 8781695123058330501190) (lf 3195245) (lf 3195245))) (node (node (lf 1368227) (lf 123159665279062) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855504637150434525356) (lf 108864805060676) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13087637548))) (node (node (node (lf 1105927) (lf 13691453464) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1098963530625744908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 1098953083654111240) (lf 16175079633) (lf 16175079633)) (node (lf 9372058511608756486326) (lf 91268055433254) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14026924169) (lf 954862088592195628) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651826838) (lf 2056240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 6125057700878335901710) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 7674728341350577111096) (lf 3326247) (lf 3326247))) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 127553751547952) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 7674737329858134196246) (lf 7047274535) (lf 7047274535)) (node (lf 3309943) (lf 8707908156658962727000) (lf 3309943) (lf 3309943))) (node (node (lf 100617059360903) (lf 1144046260975550576) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 138003205849176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913796782) (lf 127557308317776) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 116560447692854))) (node (node (node (lf 11208351879) (lf 123157383184436) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 972862741193359374) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 9002893888271801679880) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134155989614776) (lf 1062940780115361830) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 86321931657363) (lf 123159530799148) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 16846274670) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179345) (lf 101165002326036) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 1062950675720011832) (lf 3375425) (lf 3375425))) (node (node (lf 119309428007063) (lf 139650862661696) (lf 119309428007063) (lf 119309428007063)) (node (lf 11806492703664705601592) (lf 1130517868027969592) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959)) (lf 89620667891736)) (node (node (lf 7046750217) (lf 1130494775062216712) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035271) (lf 138005219115126) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722695761) (lf 15838740588) (lf 62129722695761) (lf 62129722695761)) (lf 1144024269602144328)))) (node (node (node (node (lf 1138823) (lf 131956429054064) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1107970729612066824) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 118756383326216) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 828752499980042276) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 139653010391166) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1130533258775068692) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 972852294893371400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 972886377069330480) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1008923975952810030) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 828753601303609382) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 7305649325995941199894) (lf 1990891) (lf 1990891)) (node (lf 3277145) (lf 8781713136357328388164) (lf 3277145) (lf 3277145))) (node (node (lf 157234323775510) (lf 1144030867007455304) (lf 157234323775510) (lf 157234323775510)) (node (lf 112713432342661) (lf 1130537660042870852) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444023324234301610) (lf 15972810800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810737553727979550))) (node (node (node (lf 4630814725) (lf 1008905282778464280) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 1130504670935449612) (lf 26941189349391) (lf 26941189349391)) (node (lf 184725470322760) (lf 6789149491433807593480) (lf 184725470322760) (lf 184725470322760)) (node (lf 13798700558169410289718) (lf 972867688056160292) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 112711552966797) (lf 7896107270340352737310) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 1130522263792844822) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 1062926486464200716) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 1108004263508508720) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 15033860148) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 1107976778201088038) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 972859988790083606) (lf 15638241477) (lf 15638241477)) (node (lf 3162479) (lf 1071965571556163654) (lf 3162479) (lf 3162479))) (node (node (lf 3557138469) (lf 1835220) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 972891879123910736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 1080971124496269356))) (node (node (node (lf 4764803079) (lf 139648178307096) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 738675560569667598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 7674674271766769500168) (lf 14295916691) (lf 14295916691)) (node (lf 16577798361) (lf 7969876236634862157862) (lf 16577798361) (lf 16577798361))) (node (node (lf 114358739894408) (lf 1008911881190506540) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825655861) (lf 16845930564) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 8560027918612425900046) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023))) (node (node (lf 31337759301641) (lf 9371909859828724056118) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575583) (lf 130852286480432) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 9002983967960930648086) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 1062968267906056280) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 1144046261780856944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 1099005862830047336) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 13959692368) (lf 1974385) (lf 1974385)) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 116561118724160) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 1071941932995690510) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070629994644) (lf 7969885227341442498568) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8658002029) (lf 936849882931986480) (lf 8658002029) (lf 8658002029))) (node (node (lf 117108525670547) (lf 7896026214343152943150) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 1269888) (lf 12416622745) (lf 12416622745)) (node (lf 15101313232) (lf 972858889278455828) (lf 15101313232) (lf 15101313232)) (node (lf 3178821) (lf 8707755023276515573828) (lf 3178821) (lf 3178821))) (node (node (lf 119309428007049) (lf 1008923977160769600) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 1130531062167699512) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282160193960349040712) (lf 101166210285606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 864780748853870616)) (node (node (lf 3825508361) (lf 1130504670667014152) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147913) (lf 7674512142180183867400) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722499121) (lf 16509829238) (lf 62129722499121) (lf 62129722499121)) (lf 14228750531)))) (node (node (node (node (lf 1204363) (lf 1144046259834699888) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1130481581190922252) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 134149546344456) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675403390463279156) (lf 8707745998485074772004) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1206988890263601156) (lf 1008905283181117470) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002839869819446395028) (lf 738675561106538518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1044909888931430408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 1098987168514752560) (lf 3318163) (lf 3318163))) (node (node (lf 47830836371475) (lf 1008906384169156660) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 891803996086911014) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 738672810851074070) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 9372026963314640552008) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 1130517868967493702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057873101) (lf 107764488110136) (lf 132507057873101) (lf 132507057873101)) (lf 123156242350110))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 936833944040112140) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 828737101985349640) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783975) (lf 1098968477622763556) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671480971) (lf 15033679902) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669463) (lf 1071941933532561430) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493337) (lf 675618012652552206) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 1108013059601662000) (lf 3162391) (lf 3162391))) (node (node (lf 118209782210711) (lf 954868686333149238) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 101165472088112) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1098960780235505686) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023))) (node (node (lf 810742502000967812) (lf 131955757547606) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1130537660848177232) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735787) (lf 114362497499206) (lf 140203907735787) (lf 140203907735787)) (lf 13087653934))) (node (node (node (lf 2617434119) (lf 1008923974476415000) (lf 2617434119) (lf 2617434119)) (node (lf 4362477615) (lf 137998239137806) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 9002839845076273135624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443580601) (lf 7969930279830390702118) (lf 16443580601) (lf 16443580601))) (node (node (lf 1204243) (lf 13691617324) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 16846028880) (lf 3825655833) (lf 3825655833)) (node (lf 1126021966727823514) (lf 891790796242944014) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3408183) (lf 9002902921859335503928) (lf 3408183) (lf 3408183))) (node (node (lf 48929945329673) (lf 9371846814931498893376) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 135250333057072) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 11006246948) (lf 16577798375) (lf 16577798375)) (node (lf 3539325) (lf 1071984263253835880) (lf 3539325) (lf 3539325))) (node (node (lf 3825524773) (lf 698139315229851656) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852041) (lf 138004279591016) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946225) (lf 135254426697816) (lf 62129856946225) (lf 62129856946225)) (lf 1144019869408149568))) (node (node (node (lf 9740205143286557491204) (lf 116561655595080) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864357) (lf 1130538755930636302) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 9002902895471056437256) (lf 65426915254295) (lf 65426915254295)) (node (lf 1720445434923499582) (lf 1098979471933243440) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 117108525703317) (lf 8855301942174068244526) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371881738282) (lf 828752501791981604) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 942181) (lf 972858891963138068) (lf 942181) (lf 942181)) (node (lf 3293509) (lf 7969930296323065118788) (lf 3293509) (lf 3293509))) (node (node (lf 7969822186296669536392) (lf 1144037463540351040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 1130538758749208632) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 129753513033766) (lf 16175145189) (lf 16175145189)) (lf 1080953530968047640)) (node (node (lf 7046897713) (lf 1130512367248523272) (lf 7046897713) (lf 7046897713)) (node (lf 128107668906181) (lf 7231799291609604079624) (lf 128107668906181) (lf 128107668906181)) (node (lf 70926083956785) (lf 8560036937906308562980) (lf 70926083956785) (lf 70926083956785)) (lf 1835203))))))
set_option maxRecDepth 524288 in
private def p24649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a40d781d70ad2090c12481d8a0fb17942bb507b80d240e2367c6ed0d9d1c8e0b9803b20f107660ec82b5856a0c7a091c2ad02451b0601f8401202d048e09186370e461b0283cc06901193e8e0d782c51f4541de0d782bd0ada075281cc1af207118d62b5863487230dfc2938390a0e30e04838507580ee3e6a839c54d0759076e03981af058a076a3a4c1af0e9141c623e83ae8e930aec3a45055812a137a81cc56d207141060b8905489231244820446388c6137a24ac38500ea12541db506f8ac20ed61c2806b07691cbe3ab872ea0db00fc29b8fed09860232835c52d0c3d1ce63a58738a0d308742959046a0cf05cc82a502b8a6e40aa832c2110499418e27184f6a05711ac81546e78ec61b9c17f506181c2055401a80eca0bf14cc2c686010b5d0eae1c083aaa0bb145c2e7505b8992060227fc37f02c213fa82cc3850ac20fdc1da474f835e1d2238cc64905991be60b3808c89ff00d425487150e321d5c38e86f90e9e0e4427f8636a0af0cc4115471b81c2048c25486c10dda1c6a82ac03b0119414e324849ca0a340947f543a387060e8a827c3ad209b02f435b8706a097141c2e750498626093235fc03501c20e4409186f70eaa1afa821c383008a410a823c58b0b3941162898515004d410e21483a0a083123c26f503f8aa60eb281ec5cd207718e428f475180ae40a2391c6ed0ea11bfe3ab87230a051a7e34f86fe8e7b1c2c2de871d0e7940e615e81d8a06f0dfc01683909f7b05a47de50358c0215742e7502b870640aa819c6010b9d40c60168feaa0570124815502f8ac63f2a816c1af03b140ae1ff83a2a0530e042ab847b075d409e1b284eb034540967ca8704a03f1c2c80f8576a047133c21550218a2e175280fc71d0e593fae1bf852d0721127e1c283eb1fd5127624e84cd093d3e9603b8fa4a03b114c24d501b8a8211a47f645d38706174a80cc55709020eba80bc16d202b019c04642cf8ad601ac1db42cd859a0c2c16746b78e961ada809c011001a050a808c00d02890ec61c283b0a01f01c41da42a38c82190c0a3429f85460c0c14f4f9389c213ca3a4c0771f2518d624583b082c7140c31a87230eae1d220a5c14b19de057c6d2414b82ba058c6784147829600640a34fc98c863f22806d00d201e35ac0fb8da6a01f07ec1018d60a01b306460781f91811402e5f88c1f05063022804c1ad008606fa41dc2e505ae0b8441d500781c6042a802c4492007131427c45b5803e029c3b345b18b6a141c2d850018a8a071a233c46709bd0696183830109ca06927ffc35b058d1b66071814484831b641204ffd81c60442755cea91d56176475341db8ada076a3b2c3551f390ace15986e18eca1d4c3704193830a064a7fdc4e509e5115622a861a9ff31c143a0c7570e8108360d8820d004d0dce1aa83729fef006c28f4ff58ab60eb61c083ac8e871cec3a14ff384de0c7a7f8c307063208aa7f7c1af0ad2147a243c0e9090e117a0ebc56900d2075a381c7030eaa1a9a7f6c38308023fae01f83a29fd3147c339861709bd3e3e0d48f8f03710db61a0836c8cf30c9c33c438f86fe0e3a1d4c38107513f9e3aa87029fcb3f947f38d7d03ba35aa7f3c1f503d235727f2cd5f1b26078c6ba4fe389ba10b27f0c37f0a4e0f4c1c74fdf81c604327eec4eb06ca1a2a390c35d0e413f6e1ca842c8c9b19c4273864d0d113f661a48119032d068e0c381a292ff138c33883590d15045608a897f0d1e25f208ac6950d22275a087c10f002204521bec1ad007a150c14781c486f70df4180837a9faf01241cf4fd58b22106a361c7530d853f4e29b839c9fa314e42c34fcf835e075a7e5c1af1f953f360d7856f03ad3f2e15d81d89f930d7c3434fc788ca137a7e2c1af0ac6075a7e1c277063d3f06315866a9f7f09bc16447178092044234ec69d0e2e12a27dec0e302911a36338868c9f7706bc0e94fb9870606b402580268d73114c26f43e987d21af2003c00700021ae239bc7550e6d1a7e34f874494ef29e453b84de9f6f151402583a09f6b1c7437f46b981da1ae425446bd8ac23eba351c6a30d793ece013809d831602727d8c73b0e2d0ece1c283b29f5f0e141da4fad8ade093a7d5c1af1f553e961c28fa49f5707642b1856f08213ea62db82529f4f16342e64fa58ade0ed27d1c56d03b13e8607181429f3f041407b80269f3b082c12943b9870a0ee27cdc3850ade0ee27ccc1af0ade076a7cbc33306f13e4637d86b18e961ac27c3c1851f211aee39d86ba8e631d2c39846b99f0e1ae27cac7570df13e4e2b781d88dab1d7436a4f918666064a7c7c6ff0e3a1b2a7c6c3311ef93e2e2548f898df23e1e3ab87148d0f19c43434f858df21d5c3944f838b1a16b27c0c5050a0e17327bfc1b103660c7a7bec20b04611b3636687550ded3dee1c3838909bd3de61378f7784160cd418f4f75866e03f47b347678326063c19b811085fb090417e82b28e43061c09681a28ba715041d145d18ba2143c2e946f58ed60db4352c6a50de91a6634c87210a051b6634087670e7e1b6236bc7630dad3dce07180269ee3061c0d24f6f88a611ca3adc75d0eb51da637786c58ec61b1238fc7690d931c7c36447618ec61d827b6c32f06e53dae1b887610ec61bba7b4c185016e0ce40c94191830a03fc0c84f67830a06427b2c41708553d8e2cb831909bd) (q (ReplayFast.packedGroup 6 0x18dc37586fc823f047c66144fb806210dc388870f1f2a3f9c27d4d6980ba403c11e904c9acb09bc14c49298ada3f3a3f2c2130a3d13f627e84368d6f1ca42bb411f9aca01746b386b7023e1f94494907b077635a46b8840b0802155c6b58d63075a149c7f387271f3615da494c7e5023e35846b4840b125111b623683a48fcb359402e83a70d6e047c1dd84a320da0e2c20687e520f640bc6b890a5205234063848fb1094d1f9608f86b71aca0e9c03484a300ba0eec6b087e51ae23e8c8528d010116056c42847e59ac2128c23d8e27029e056c3f28d0120d226f2836d06d023e358c2018d6aa0db359402e811f077615341d687070dd2359c08f83bb0872359c7cdc5fd1abd38ae28785aa89fb152438786e90e6e1cac2de84fd0aed345e7158d169acb3e6c6b24f859f0a15da7cdc6b700d23e6a821c35706f11ade35b8cc29c6b18ac23746b79aba38d408f83bb2086100c6af8d6300ba3f5411c87070d6e02f400187051f2a3fac0f28d610cbe35ba821cd5f03d235aa7f0d09d0d413e4629580910062087404f8f91071d38d608f8e351fc93ece0f48e2e9c6b0fdc6b24e27a05211ec34e4d1d860a064a675c5250aed336629185ef0aed262e148846e928f159c1dc48b78dee3f9c7ea48b586ca13ac7b847e599d635840b08d688d4300c47f0411f823e389c3508d010fca2122450c8a1116e04644a348a1823a046c45047e59316047408d89450fca22d266bce0708fe383a668c30105a11a8684a86a10cc6334266ac03f19a714dc1d04cd19ac2425485186a1023e389c6808d672152406c8158d6f053e33ac0a9906c8ea7133c27b411f8ea605dc0b9811f19a219748574cd182ee3584494c9291ad532ee1998f669973120471a4ca39a3211ec68e492983fe357a34ec69d0e111f961ae819e8fc709c4075411f9ace047c855475d921e048447a411f823e00e484b46a1a146424a34bc75d1c2a37ec0f48e04823f389c6b390990ea605cc0bb90ab2146047c6518cd3197632e46688cd50d2e335c32e8cd9053e0a0426189288d2f0184821411f994a359c71390990ea605cc85590a31ac63404048803106fe01644c587e30fca1f9c04280811f6622d408f8d650d2e1a8437b870d09f542ae85190a99aca0ef46b1504380623f842a690428ea7428c6b390990ea642a2715c47d08fe38aa84ec6e90df51d4e35d806b0ea6427470d83d31c5d426684c90ab02e605dc80d90af853e249c8578d609f6706842668fb2a15f33ac1408d6ea15b13940d050aba1464264854ce27214a262a853c7270aed42966b28d6908fa34022e9c46d0ba5428e03583b2a13f01ac3a95099807e425e84a85370746130c84b806b21253ece0cf81a106160c3426780eb1f65425e84a873f212a1d4c849d0931acd42566b3909700d6425284bcd6707664252582c41901392c0e5818b0509bd13ee1c784fb0759389e84b8067213200440a4814506ba389c01c803f213d428630085869c4f019c7138753213200ec01f80111ace1aec0b6814502920d747b884cd09ca132c32e84749c4f425c0339099002205240a2835d1ace00fc01c8e27213f3dc4267842d1305425e04290989c4f019c1d98e19a12e389c1e98e18a13b0f741e88e1ca133019c84c808d02d6358284dc567076d426680b8d6700ce0ecc6b490931aca262c23d8d711f4635740f28d5ea12f0f1c1de8e1c852b0a5423750959ad60f1c6b250939ad20f146b250858142009a836c281106941a607186d9029240661ae8f6389ca3dc23b3c55d1f4d1d8e26684728ebb1d7470481e51bfd1d760f681ff1bf11d5e2b48fce8d771aec71283bd1c351aee1e883c51c31002e35d800a8eab15bc1db47538ac20eda35fc1550d7d1c6e0aa871a83a701cc0e9474d80ca3eba3a5c1850ecd1cfe1ff906c8e7719d47b147258706424a38ec5df20d11c4e1c09018837306a40dc438d86fe0e321c9c37f072507360d581cc875f0e041d746ed87ae4212350c6ed0d411aae37686aa8e171c7438546b38e3a1aca368c73f0da11b6e3a986da8d371d7434d46dd8ec61b72375c73b0e991ba63a587128d5f1d5c35746978eaa1a5a281c7250a050bfe37582fe8d371ba417f400b8d36002a34bc69700151a86350800aa07f159c1d8500f80ba40fa7c9c4ad1f251d461e68750a0030e148074ff5835a40020ebc1af03ad11563398454890f0e242434fd580c63fd21c3c3871fa93f5e1c18fd69fa70e0c7e94fcb80e63f2a7e8c5631fa103ae0c480ea8c3719cc30d421583620852342c6710d091a2633886888d1719c434541d5835e075220dc3870835063e0c2818e832b06140ca41c7835a071a0e2c1ad038907060d681c0838706b40e1439f87060e7a1d2c3830749165e33a8596876f0e141db445f8712117a0dfc1ad037d06860c381a0834f061c0d3419f830e067a1d0c38307410e761c1839c9f4701cc7d144958ad61252817c073205d19361af864c9fbb19c47ee4f9980ee3e627dbc3831f6d333e02e8063199d424e21383a0a1230c4c18682c883a706bc0a380c703a5423e0928026846702fc013422f845e0c14119508d8c9219aa845c3eb1f5d3e267f58f890955422603583b8a10f17642bb5085806a0e42841c06b2103159c7d742cf87ea0e1424582cea0ff16342d55043a04a0eb27bcc53d208509261ad8f7883b3) (ReplayFast.packedGroup 6 0x3e445b3482b8aba40b418383190462134c26c8aff205e40e454f8b0f0cc62c1c24d847f02b20bc44154a09802a0c1c18a80470a7243dc7f78a090c460a72504c31509b240e48cc473b8f52004c00a8307063208c426e84d3061e136439d8b53049e28240f9820103fa2c2c18a84d91456291451a85390ac640e48d14b0b89ba1ea426984d90e760c641878b53049e28240f9820103fa4644218830704622c2a8d2c7351f6a0e3a8d1c51f2333429430d51918026005418a84d900962c248d28afe94130c641878b53049e134c26e84d90e761ea40098015062a46448d1838b233207d40f88a0913ea46962b185372072147c32f861aa34746444ec821d060e0c64118919f89ba10c446f5191860e0c6411887a909ba00fc01e84312321233e14188cea3334664025803f13d546664fc803d16012d4e5a99199233e27ac8c982011f9e158c584519fa3322d4c8c981f303ea3f3c2b18a08a33313743d4803f08620c1c18c823116a6464652488de96a713740c581891f7210c43d4803d060e0c641188b0b13b2079c5168fcf0ac608045224b0b843a237a524cb0b23222922585c219043a2c2a53bca77047a08e45984a7789ba134c26c8a59047629da596c18b030e03223d4c307063208c426e818903162cb45a98a31233e2bf410f87a9233210c23d4cafd043e1ea28d0c1e113e1467e18383190462466e0c4818b233d2cb65968307063208c40c4818b2336086c10e8a2b233f070c0d6850b004d466e18383190462466a8cec34306dd1ea60c4818b0f521eac013519b8312062c3d687af004d46661c187ad004d465e8c784032327464c0ee81f313d9464e57d81e713d5463e8c781f503d22bea8c7cb0903ba2ca2596c307063208c40c4818b14922cb401381ad161608643d64b2d860e0c641189193165a463c0ee8b0aa32713740c4818b035e009c1c1850b0862464c524919703862c2a8cbc2190f55464e26e83830862464c10d87aaa32b07d452251938a16464c10e87aaa327070c5155191843628aa8c7c50b0385436e2b7807721b5429614781c08b4b17147d7459f8b3e169428f4109821242928c6c137027a009a8c5c21104a504b61ae812d033d04be274812f034146261ae813b033d461e05a8194a30b3c0464283c31e3d31561de83d518a9460e24284dea30303f414f45178a2e18b212ac64109ce1a22128c255061a09428bfc0ff031d45b619b916ca2fb4244127517b89c60d8c34551798162063a8bbc4c7227d45d627084b509e545ce2b681d4a2e301bc7dd516f86a21a0236dc44509f10a1636d8284a2db03f40ca4fa98a7e070a30bc0e50c2e117a373c0bb1f511b4e37386d3044145ae17a8376a2d314fc0e0516781623e1a8b2c5c71f91458e26384f8a2c312f489f4fff839e3ffa8afc5a70b42147a8aec339015e065407780fb0102083489d515b888a13c28abc0ab22ad45662dc8680a2af028c0135155899e10ba8a9c42d22a314f41d1514f89aa10ba8a6c10108e5452e27184f4a29315a40ea51478b8e0d8c127914580de094a8a1c6ff0e093db619c8f6c88af115c075514183c2392289fc44f09f144ee0578195227608c289ed139045544ee11580fb227314fc0e2513786624452158c1cb056144d627c9113889e444a899c2f906f544c603280c8a25f0a34896c047038944ae06c80dd0456019488151298b5202cc118472189ca1c82893c353224b0bbc1bb510d86c24432891c71f033144862b583b0a23f114c237511d89c6443a88dc1071ecd446617a837aa22f138425984f4a22b0d541bc5113888a2692888c6330cfd44262709108a21f12f427a510d818e3d8a885c4bf09e9442625684f4a20f031c12950df9f02437a882c56303a9440e01e808ca20315ac1da50ff8836137a7b6c0af03250ba61a982e91ed943f602381bea1f70bbc1bd50f9822e18bc16550f78a72070287ac1c1037e14140068fcea1e701d41d944ab89563ec401a86fd071d1b660b386d89f17058401a8f8b071d43c629c90ef807a070a84fc3f7213d044e0208113030a137a7b9c06d1ee543b60728026a1d7138c34450e980e24202873c54507f21c9265cc06f19714176288905ca1cb18142c350e38086070a870c5430381437e2ae8586a1a3151486850c9808e432286ec04301ad436e2a2804b21290a4e0238293037e0ce48034297808e150c14b81c4a1b301141cf449389260ee286bc54500960e9210ac5930429435626f80e508bd434e14781c4a1a3012c1d144898912120c26f50cf88d63f5a866c53707f61c92865c04b212d174e02485d28e4b011439250c98a72431e14681c487d301dc1f450c18ac243022cbc4170b2d43162b08586a18709bc16550c187de400285fc56305da075285ec0290e070144807870300fd08961458224a177102c01e9016a173150c0e250b784de0d6c16550b58a0a3eba859c3351ef904a609480eaa163019c0b5808ca15f00f40349096a15714e40e150a9899a13ca852c62b08ed089611281bea13311f41e283aea12f158c29c9095a05a3f3c0e282490385424e2a281c4a0e30c34118506d8a8a070a34ec6eb08fa1a72834c03d037d418601a837f01c2002c830504d80d641627cdc3371ecd330e2d4860a8467038c11986d89973092c3ab4ca3994611f465c470f8a4e3e1435046eb80c241c231bc6131fd6))) (q (q (ReplayFast.packedGroup 6 0x156c2b183751f9e094c81681af0f462b340c4818b0e9a1ef404380270f7e1f863eb826b15ba289c56c800515a91efe183830f22491ef618c830f0ab6158c1ba8fcf04a6134c0d7902d0e9a1e8c5668307030a13641bc84f70f7a1efc3f0865f05e211bc895886a8fc31f843eb81890316009c01e87ba8fc32bdc1b48ad08f7f0c3c18a84d90cae1974833866308ea0b2c0b684ca8f7b0dd456684d309b2192424b84a10cc642ec3ddcac703e22b423a6c3f70e99156e473855a8c6f2a4c513455b86321f84566824b061e09342ad8a77231e163481a455b861e0c6412681850f0a2b342ad87e106ea1e8c31b83bb231e137426984d90d7a1eea3d1c18903160e0c01f80268c6f2b343d183190ab60c1c3f0822b06ea137426984d9085a463c31b83f70f771eec58f4637a31e137426984d90d7a18dc3ddc1dd16051e8e3f087a31599156e3f08acd0ab61e8e51681dd1455156e187831911ce093426e87bf060e1f841158add06ea2b3412587a30f7610b43de855b0432021c46c455b95f6333c52b855b012208e482747bd8312062c3f880268f770c3c18c824d0f4606240c5803f1442009c28d87bb14ee40cc8c747bba32e1eea3d1c18903160ef452c803f1442009c28d87a3206629dc3de4a599602299458d82190472232a473c7e1159a2964473918e9527086456347a3860e0c541dd83c7078a45445848bc308d211ac10c8bd715260a8414187a291cf092c18383190fc208ac1ba853311ce417c3008fe30806161a52cc319061e46ea3dfc7bf060e0c643f0822b049613741c1842d159a0c3c5968a59049d2bc610c8b008f7f0c1c18c87e10456092c26e8383085a2b34187824d0f7e29dc52cd05f231d1f8656e818b03123ee426e842d035a0dd401e802714b22b340c58189035a00f40138fb915aa13641de87e1159207a40f28ae515a2102c86484710fed29661c28ad893db00f48cd4005877a00c421b84fb0e220014357809e93b714cc4ed49df8bd610da4edc58d0c0216b24ecc65909352456299831509b2163428f865f0cb2186a1bac37501b918de57d821911b10dd68d5837515c913fe0fe8b7486eb46b4566824b06320c1c2998607236e08ac52c89d9122a43144fe8a0f0aa6062c0c48fb913f200c418c8307061e161c1dd8405235228144ed8b2d049e40b415284ff142e3e8c32c864913c6286c1ba89f508fa17a41b4897889ff161c1dd847b0c6e284c32f829713ea13fc4ef4915941e062c0c48fb906320c3c2b185610abe28844f6824f008e08ec48a86632365245650b89fd09a61364502849708e211ec48a4a5996ce2b3457891ad237a158c2b08a58a37b2d9c5668af1063246b418782530496181c29990c51f9e29660f38a2d16622c7c8d48a58a18b0fbc2c34b67831606241838319236e08ac7dc824b0c0e14cc1dd8b67218a46d25b3cacd060e0c648db822b0496181c1dd818b03123ee429986630b0e15840fe8b6b07862d9a578c307063246dc115824b0c0e46b41878af107763f448ddc24f16593eae2998e2b0b0d2bc60c58189060e0c648db822b1f72092c30391ad159a2b547d591bb0e0a3e540fe8ad10cbe40c457851bb95da430456c855306320624187818b030e0ebc23c814501922a6c127847d1fa210145704faba1822b6402b818b03123ee456a802d06320c3c0c3814f00fe1aa47ca80c9049e3f442028fab05e240c40c1829715e146e60f981fd15fd46de12585330c0e16c42d6850f0882161a8d9c9f5060e0c3c50d83750bd20da447f51b185da0a728d6c24b0b1a180c8d691b3236146d68da83cd07862e2a8dacb8307b22e828d9c5330b5946c68d58ae4a35b46ac57291b10cae46b28d8c24b0c061634269830f0d1246be2ae85cca35b1574125858d0c060c1c18c822b0a7e062c0c48fb9062a13640c386590ca211bc8d681c5053a467c2e681810c82190c0a651ad8aba06b400a903c9f5b0c64187818b030e03247d69000a3572b3410089e6a35302446b451a780ba413a8d1c6890b990ebe02b83aea33f06240c28047021946662c68feea323078c57e477b8946062426c818b13162a1c23881550ef61de4013498b8312061426c810d1316042a863c189030e12340a25045837608aa5a9c05700aa014c5a28b130e922a92585c20303f62cfc8638afc949f14f41fc8a49884a0e82405cb4b070a2d141c184d309b2197c32c846f16be125c23d880a944306240c5904491cf0c64187818b030e15742b1824f0191238628785b2919f181c2c3424b84962b32415cf8f071d092e1258ae88f530bb4816473b8122027a125c307063208c43d4824b13ce1cec01f821d233d1cee26e89d9007e00f401d8431149228ac0fa8a450e76197426c847111c11cee5108a2b060e0c5426c8a4f054211d4467424b944e1cec3d48307063208c44158b0b11ce2d4c1008a71165a092c0f38b2896a708045a98b8f009642960f98b0896a70f0c7c848e791ce08045d248e7843a13742b38faf07ca10c422688e70be22b92585c07b01b920ae0f9882a941328245ce83df174128261e483cd176d20ae415807b232608743d48307063208c426e818909b2062c7dc80470a7210c40fe8a09214a11d44704a0983ce2c5a415c1fd0e76157410e87a9060e0c641188189031632e47e7902d10563ee487b8a090b823f4417683bb14c2) (ReplayFast.packedGroup 6 0x15f417a847322a228ac8da867d0fc115460b18229049600348558533038a007404489e7035a134c187831509b20fcc24d855121921ef4147868908e6186c28f85a10b461d3486b82ed05ee07545138a2b0cfa16240388a5903ce0ab45a2848112ad1626125807907de035a0eac319061e01bc12981d48aa314cc0b18229049600340e2801d0112279c0d68319061e0c5426c82cb09ba01bc0ea82530b1a147c311861a89bb13743df8b1289bb079c0f58b3e87e7058c114824b001a42ac29981c5003a198c0d68533060e0c5426c865d0c360a7428f85a10e9a1304264919e8453010c114416381121d0c2b1816313e227ac0f889f5205e02240f889f51436278c269830f09b2198c32f8659093628145098a170d1211fc1f986070c0213c4507867d13a50fce0448a0508fe286c269874d07e6154450043f387760fbc1fd89fd13f20184389803720a1058e04487430ac6137426984d902c62bf48dc902f153e014c331865909362c1c587815908fe0fcc3a683bb0b120fbc7138b028b132c442698d670aa313c42ff89d087e72c1c26986070b0a359c27883df1331058e0fb81f3167e16240b181a986320c3c83b91452071058e18784d30b121a2c5b18b57205e2a940d48563035e14cc18a84d916be0fcc32f85510cfa2d142508b5b0c360e0424086130a5e058a2c4c563035e2454331880a82c7058c40a85890a3d1d0e8c98b1323422bf238dcaa914c22dac5b88a3502b242f234fc7430c3d18de02080d48a331a7c83544998112279a114c53f0452070a044c499159201a40448acd049621643dd449981122b440f28acc8113134c26c8519029e05dc0b5894f093206bc81c87a30936232c04487550c6e2a6c56c8ae115e601847134089835e05ac0bb81710312062c1dd80891442009c8168385054a2a6c56c8a8100c22b8423e871a9197158c3bdc2f12059126628c816b02ee134c26c84991196276484f4499929e1264065824a8933253c28c88cb011605ac26984d902ee126418c830f062a1964168808514421d34300824d0ef5253e28c816b02ee0194034806b1196134c26c849906320c3c18a87bd0cb2095c168877b8ef62b244a78a6917622eac5d0823f055a11fc47b494f95da061c4c58a6f14fa11f4156894e931708fc3aec75d11351dee2698319061e095c26c8499156a29445508aaf157e2b1423d823f121d146618c830f09b214643bd800d00ca01a4033824d15422a9452881e903ba08e455c8a9f21920df4542847512191dee28c8189030e092c01c808d144221644c58a9b028a050c15f877a93172a4c7e58a9f154a07d455c4859845227b23bdc4d309b20fdc20584968a3314640068039049516be08682a08ab706240c585ae8a33299442c8a770a320194034806b1526156c331811709a6136424c898b14b2077408f455b8f7a01ac03480650cb2297228cca7714ca216408b84d309b202342ad80cb0a322a4c1fb840b0932262c52c811f03ba1dec5a545199442045c18c818909a60c3c26c818b035e40e47e7802704a60e1428c84a1023e2b340fa8ae50c02468a53bca6510b229dc04687a3035e2b7253bc1170632134c18784d900ca01a4035824d15261ef432c84a1023e29740ee8a77163e2bc459b4a5d89a6045c26c84a1061e0c641268a5d168a2c4c5ab8b5f047e2bc6240890e9527463c5494add8806465c549cb4f23222c4a532c8590a7e29940e14a8d8aca173a542c4d908064544331847294cb08a4125808306320c1c895485981a2092c041806914ca14fc0e2828d10b129967f888cb0a66181c2c38a3b8a1e16b242cc0d1049601ac03480cf06ea136429f837d038a11d442c866311952166125804f022e134c26c849914b206ac570827b10b229a45c18a8d14760244830485990b22a0252cc4d908e2134c08b8499164a2c7c542885988fa055442c4a578a86434a524c663053928fe0c4818b035e01dc01343f3a05e158c26984d900ee40e47d783b907e6126a51cc00d019128b684e838e94572d8c0f38b3a944f2d5c0f38b3092bf1da41b74949969e0f3c5a248ff80ee3f32473d0390935232e5668ae503d22b22435c86b16260804594486b83ce07bc5a747e1920e257c12f8b13039625223dfc1fd162d1ef600d801d0aba24523d4c5330aba4282005c00b01d91d3629985868c6f1d3431b83c107ae2e823a6cb83171e0f2c5c546378f7a2e922d7c50b0a1a009a1bac53d007e0ff4524424b8c6e2b3412581ad035e463a125c375049600f43a68acd03ea2b1a125c74d159a062c0c4802703d207fc2858a210ab60dd41258319060e1efc2d7822b038a2b443d48ac88f7f07a40fa81ff011a28845638ac915a20714175902c8b5f1464285844d088216ba3dec3bf17851d3657286378ab60dd4566824b06320c1c29986070812161c2ae8563144200f4067822b14ee0c64187824f11960c1c187826704ca0de447f455b8ab618dc65c80d88c6f2b341ba855b0c6e1d340d787a3049606240c587bd0a7e00f40e28a21004e40b417483850fc11ef656683750ab618dc3a681af0f460c64183822b09ba10b446f474d842e27b43df81af0f461ef43a683d3148a0864584474d835e1e8c3de874d232a28aa3a6c21916122c347f089de8c6f0dd4566874d042e43c431b47bf947e08646b347bd95e228e23a6c319061e)) (q (ReplayFast.packedGroup 6 0x2bf2613c32506e12f6e5eb90e3053119fe1a886c50ec219fa5ebc2990a860a72520c26f14812f4e14d853f10312f0e01d810c976f0d143488370976312bc7b74bab899216143374ba583f239221a6c34d069e231a5d0cc37184a07e461d4b9d89ae11c25a7cb4f181e35dc0f78da696772cec704914118912cee59d81ef03f637e2398c57b0c151cae398872a971f0194034824c970f04c47ff4b7198a2393c0f08e10850f0cd41438b709677309c0f18c3483770cd40dd8b3a8d8f07f410081e71ca505960b286c69707116431d8623157d1c7e1a8871f22dd2df625d849c96f30f0463a46c384de0b1a0b2c6c302c92dd669f86771a752dc6111831e96d7313c628867718952d9e0d1806d1ee12d8e6ba8cc7047e365a5afcb5b13ee07fc5054b5b93e62d041018b5096af0c4c1154b5396a607dc0f58d5c96a7302c0ef8c08969f2d3c0f681eb18312d3e6be8203181512ae29884aa969709bc32182c8968b019c0a44b3b807208aa59bc253049a15a4598c06920592cb67598eaf0bb23ac242cc64310b128962d38a2496531a648534b25a2e63e647dd807309392c7e1378b0d049219cc58f413d827a0682275c2e705b6210217ec4eb1fba21640d18f710b6e18bc08b80bb05f92c7e137824906b619d45184b1b8c56040414f4b138b5208ba522ca450ed51c7e38f81968cff19fc87c8196962306cc55a4b0f85b61f42373d16f0dce0662586c335037a18a414d4b0b8d222712584c12b211d2c1e05b81949607049422b4b01831209c47bb44b98972060257ec103230d2bee21f8cc295e3184c28c4aed9cfa3a0c33b8e7e95cb03d4081802695c314148254add8ad22b660398fce8fcb0c4c18283190fc92b46189830505352b260788026958b21044aa811b114d2afe139861a95730b9c6c445198a32280240cc29b053a011c0e14817902e206428f48e58b36239255ac271004d2abe3148666954b29a4006803f0772104a550c24f151a094a54fcdcf1ace078c6bd47e59efe1f9418f4a93808642aa546c06f20592a1e2c2860e950b09cc18f4a7d863e3dfc107851e92bf257c7ec4a778ed20daa538c045074929be00f814894d31054844840c94cb01a47dd4a6190b22a347ee4a5d850e0c7a52cc1070329172e2e5851e94a3083c2cb4a458d4a0dba521c343033129061ae831e947f0cdc88d41218242065a51ac10108ed28c628f8a2703a20b22515c59b1bdd289e31e86470a3d289619a81bd041608b2510c5c10b8a147a50dc94f22b913ee1de84fa81db00cc07647e187c61f823ddc4090f7506a61ec81a88b6b003c2da49d18c56274250bc34f22b11efe2a487be9427018484c4a0f86964442504c075218d28161ec9030940300d47f544938ace124a36cc0670db1089602182248c6b0e1431a471380c21c4a4fec3571ec516f62ef8553047a162c2de49f986660642236c54108d927d61c28a3e93e3012c83649ed880633523aac0770ea927ae0258ff493c70d4436287610cfe065c317811709352766272910a93a73d9c0c980931f3d27461378107236119fe1a8867e933318f4323859e92af138c1af8688929f02bc8b64949816245fa48ac643059523d62e38fdc9197290c52084de80170244017800a90d7046c0cb485989d60d94344484b8c56453240ac3630b8e1a1a405c63f2075108621084de8b77162c2dd40ed850603b23f0c5271f0a40c2113c53f044e070a236c04908d91efe29190868f7b100c837473f80d21cfa3ddc563088e161a3d1c06701c6059c0a4474d896e19b23a1c23f07e51c6e21285aa8e1b01b406446af8d5e2e845ce83d117051abe3578b8b078a2e1a357c3bf077a2eda2c4c119153513fe11e891289bb14f4022842909820e9224cc23d12050fce15688f487cb14cc46741d5803a3fda0d4c15f1095058e1f28089884a3eda014cae90112126443583f30452092c03b808909320fcc114824b02c621ac03780730632134c18784d903aa08045d28ab914e200a40d4825317a612845ed823d15e10756044849910d60fcc114824b00e607521f9c3f3169e07ec57e43f384024292014c58d01120c5426c886b0ad2058c7e581d5040207cc5d28a711612015c29f82290496291400e800d005202447f781c503860a3c10b861b20ee08d405e86b50d5e1cea0eac08902c625245528b45169e2d4c0fd854d15fa0eb429f82290e1a092c51886ab001a00a403f8b0b02a22a1a0b1c1630406080459f416389fe2d3a044c53302c606b4114824b003a07542af80890b1a180481e40898112279c1f984dd16ae07f45bc44dd8112058c11489e707e6092c26e80770e86075438d85888e872d140fe8b6a8e370eec7e886070cae28222c4c5530112058c11489e707e61c6c014824b009e0eb438686ab0b1201fa38dca3103fa28d22c4c1630452092c04489e707e61374037807703aa162432b871b03fa055c55243f38cb207562c481630452092c0068533038a02244f383f316be07f40f38b7d166e1ef42b182ed03a9162604481630452092c03680d28aa30bb417b814687e702240b1822913ce092c2a88aa5144a07f40f38aa915421ef42b1807700de2afc1f98aaf14a22ad41e691a88aa3154418a830f0ac60b44269855d0d1a058c2998229049600340e2808913ce158c26e828f219215745138319061e093c2b084d90cc6) (ReplayFast.packedGroup 6 0x46cc32b86510cb214cc2c1853705c239a42af91b118bb195c32886590a66160c29b8e690abe19dc76a83bf07b23b741da8c5ca3633b6477783bf07b246c2716c5370a6614e471b8e231c5a38ec1ec909f186546d629b86590ca246ce76b86570ca219642998e69077e0f648d951ab8afe44ec4b986570ca219642bf85330a6e44ec2c191ab0abe0b8473483bf07b246cc8d88eef1dba3174348909f0c82273a8d9c6510cb2160c2af8edf076a317a8d8c677235b31841da8ee0a35725cc17091a39dae3ba676c86771da939a67348ee89ddb31041df8c429ccf06dc1728e049c6738cc0ef8e669c433bb433b8c6f1c4207dc76b4eed9dda31ca619cc330cee30c27c7c4d508dd3d3601b8f4d0d963ed41c94f4d8372077c13f8e709cbb38b472e81df1dc1396e01b827f1cb53bb671181f71db132866b38f09194200dc72dcf8f072532866b38f4d04fe3b9a61eced503be396a617c0691f9d301e7778e3b03be39ba0adcca118d630bc62e803703be30f47d18c0702b63e241df8c7b0eaa19243a74eeb9cd238cc0fb8c949c6738cc33b8e369cd33bb433b8eea9ccf39a433b8e66a30f07c475c51419c6207dc77450ed888a43b289dc65906f532566488c970cee3252876d02309e1418623784cd09e938b671683bf1c453dbe2568f6ea08709b48304c2784d2309a7d6c3630d0d15862b083b09ccb01bc7e2419b86a2066a71ad1a307b60f3c7424b4b85da2d2a581d0e91f5916d60c285b481e703cc58149d1866e274222ec331208509e613c845c892701d42494ce3863200a42cc830704612c4619c913a846701b411946bf86fe1afa1ccd18716210e263158389021238d4876847681f318ac1cc80f908e5319e63383d3191d338614d85d3053133767328cdd19c608ec6704e659cca45047234b1b86020b2a568c2f7163504a600b800d017103c60788128874b15041d2446988d20a72435c34310d511b62368ad094e315bc28f4429885229c28d1ce8b07863a628b8cef318ce45c464751a1989231041e08c42876f14141db519f86160c0414d519b81ca04328c9c1ad23250a2e59d828b16a227cc5afc1ef16292d6e5af8b5a94b30cdc52c5197981a364c0f78d7488ab09cc22a519587b63bfa520c18714812d7e5af81fd04022dda779cef31e160f0c7935193836208b28b8c3c118ed3bce1e783db1de52ede1938bb6a1874344219412988b604a2494d1711252430a8c8c5350a720a6a61dcc3b073d463e29b83a298770cdc081804503292c467038e4703c2311a363c6c7162207a40ff8c3696231b1c61d81e518b52b9619b8b11053a0a6c0d68ae4a30f461c61c81dd1855461e0f981e71bf93c767e680b891c302b401342718a7e43ba094c2710251189628288e088ab189422a40f981f2009a53ec33514f91a36180868c9c2b00e406c4dff9e3a3cec1e78c82985b097c59d4ac98a7a0e72538c53d14e1297601d8ac901190a2e1458a5c974330b470a8dff03c607ec5d04e15985a080c0f68ba09bff30a40f78dfa985b30b46ff81df03ee2e826ffce5303c2316a616ce151bfe07ac61651738a22117a8aec06d00de1b0a8acc1df1abd453619b8185156b3dfc55a831ea28b01ac06d4d81847a08e46c04e65847a08e47325141847e3aca895c0b1032532ce7588cb3043e381a158c347056129be00b8a6e8dcf1d84362820b06b61b9a7f0c6211fc1231e1a28343118d44961808688a24708c40239138a23727c48b4900908654446125831ea1f30b4c1bd49e388a6278a871c131039e0b32687d00921fa0652686cd0d0bda343a562c8c5158943862f78eaca1a70d9442c825502910bfe1ac82fea18f06cc012801b028a0b42862cfbb14ca01cc0bc4a0f8a7618b205ac0fb01691bd637a8a0e960f0ce4583467f86b619fa73ed0e122d240244f590fd1cf942f60db8d72a17719240a24645836e357a05ac0b5031d18ee31d8644a14f311c62483cb18851916322859e9fd315ac7f4434986920d444ac50a584120ca434d50a18666410a810c511204126ce007801f022109f636a869b04fa0882472c8e5136523164628852a13b17846c9509984561634847c53f0b554226198912692bf0d444af508784ee0b22340c3450d01117622e861a8c4f11c42398627074141b636287610dcd41ae4e289110b72270a830c11d056509d613a82ca85ff0cc41bc4285850a0bfa1a5c5610a3d091618182ca812f091404b42b3869618cc1598a0ea0bf08ac828c53f2061413e0e7824ca097082c7be903d845a010c81dc539038940d613b90338c421152818c03d038919fe36287610cfe0c4c3734ff78c9204cc38c88ff16f93fd629c822e951b158c54646e786a21b9a090c34902413fc602590929fc73f8c48f82e112813f8e16b82db12453f86313851e9fb3010c85c438987120e0c2374fcd8086010414c45cb8b92172a7bbc29d008e0a6a0ccc351033139f621884d508e92f5e5eb803d053139263488dac89d713ac4a082df10892c1650a86771419029e10880a71609382634888f2918b047408c88c49af716dc05d8250948b01cc1284681948a1a0269dc7db0d22206a66ad16f06a2448a5ebc29917ae070a667c26f0c52188c5184cc7827604d40134c4f989601cc1264a858ce62a12625c253049a15a481642159832302c0f18c08812f025c10a4afd866e)))) (q (q (ReplayFast.packedGroup 6 0x212e1df8b1d168607945b446cf877600f4046804f09ae058c7f8884b21a1058e0b186cf17460ef45dc46cf87a20efc5cf4163970a2e241e28b8c809f0eec0b186cf007a01ac04683850636136c0d6804f01a2033c04e80270e6603c4851473386360c240df81c50a7e08c20e3d01720ce03aa027c04f15ae0eec0b186cf16d600f4035808d161e0e1433a84db063a0c24268831709ae06b42a28ff11266127c7db8a711fd2159c080874308e60df40e383dd0e662c9a3a1d01b03991cce0f681e916922d041ee81771699058e0278b0f02c62e4434fcb0f035a151453885739656079c5a84163809e0eec1f085730aea080c0f781631f4a2c720b1c385074e19d426d831d09a206b402589f10a8a3fc4499821714e23fa413d856702c62c6459c8b3314ae411c59a87330c261a7a2cec58b0bb21672367c1ad009e27ec2a28a7113de2c3c4ba8a0a84af1c94118404f870a19d418d84db0ce60c742688311062e06b45b583db009e29c47f4851f0ace1b3c03a807100d62794168825713ba27bc50c874314211b3e5b583db035a013c53883bb07ae0f4c3678bbc978319f450e4bbd93de25d60f489f28d9f06b41c28a710636136c18b84d7007a070c245901720ce03ac0139157013a033c281cb4903d22c8a245cb4d03d22c9a0e6d06702ee0a72027cb6b07ae0f6c1dd85430a7e1414293837f06220c5c80090b5009e01d403b806b13ca27bc5038a0d142a27742a789751422162c11f81cd1432196c163848a839b06ac30982ad0a061b3c0e64b05960a28725cbc3850636136c18481ad01a2023404e8231004e03c40df4b6b961e2b9a5a9c1ab04f602340a7837f0636136c06780d114e6291c04e805b004e297406f800b15292c3e0d685390695122e33986710ad6122a538c6750ce60e145384aed88f60ea2234d0d108d611a2516c5fd0bc62d624e6c3c114011c6e33a85d70bfa17c4501871b141925be025831b061225ba4cecb610c262d724bac67506360c44338856721d209342ea496fa1ce293c118434b8cea19cc1c2834a8c9f11a4868416396462c745908163165d122e245864e91f70ab4240823b11ed123624690f2838f0c6c188824f062e0b245e08b4916462dbc5de82a90bca08ec47d8cc31f82071a4aec95d078e0f4c5c2495d973e0f045c4494392860f041e58b8c92872e8c1eb8b849273059c7fe49338cea19cc0d683830a8a147a496c5290719249e2a6854f164124962938525172d10f6868843d21ad10ee516843a9107017483948718a823dba1b9c2f506e52176199819480030ef429583ad00020e3a426c21503f607bc6ae4637807618da41ec3590d111d062728357034506e6019852f03711c561478fd88d3b1a7423e85010952187c3a087148df3019c01d86f89073086c476482b877e36f2366c0b10865160e58787da892b077c727448f82b211f425444318cb236b20adc031234a1c72084c4310a6e14cc29c85830cb2194432b882b021224b424783d902b630cc0f88b6a891f3bac8a08c94821320ac084913b0a6614e4328855f0cae123c24a86cd1662190c2aa46cd9c6638c40ef8e628aab1a54347896e892b195c247882b0a7238da247c82b0a6e14e424784951c4607c47494495821220e42cd848f105610c429b85390b06148432c86510abe195c1e883bf194220f43248b311cba3d34701849500d6034486090811962336c68f805f1c7a00c4153823f0aaa0e4c36681cc907b0efc290909f1c5a396c79c4839891e10c429b85330a7219642af8f19180e0efc034902d1e6a192484f448f821244ec29b85330a721964328855f0d1e1a5424788391c3e30f47d18069205a3534324864312f6427c23e8ef6907319dc2fa8e90891f04242188651077e123c33b85f51d3e160c2af83b4891f10c41df81090d2a1a3c41585330a72123c71481f11d35123e89d85370ca2195c84f8641091e11bc4ba482b90e210c2410cb531ac235dc0f08c0e8863042432886590b0614e42998537227610c44ad892704d60b84576443192b609ec2908695086220ac16d82e7107a09bc14d8337104120ae8d18eef1c2e166c01b882a88634604568887e821344ec2bf85390b0619643288431107204244ae82e7109a46044414109907210c432b86510cb2160c29c857f0a6614dc89d810905ce249442e906110c5249629c857f08622b444e68925135924b67108e1f03ee31aa492c5370a66195c8764109a33e25cc5688109108e01f416f89430c9225e42528c95011a019c03486c2907321c42c1857f10722652438c6510cb2160c29b86570a6639a42af887118ba46ca438ced9077e0f648d648398cae14dc21881090ca2196429c829f020e2b4429985830afe39a44388ed711060efc1ec8edf1072317a438c6570a6e10c408486510cb214e414f810715a214cc2c1857f1cd23ba44388c5d110521c644183bf07b23b84630883980d60232218c6570ca215fc29b913b133a249449c883908623b5241cc47705ce20e407f88708863195c328853712723e3c2bf8583133a24b432c85331cd23ba462e83d107b23b9c63080d1086224ca49cc57f133a24e271bd1871c6d3b562bf8583133a46d4496499d8cae19442c1857f0a6e3b544ca906113393b5632b86510afe14dc89d91ab1daa3b728d8c0d1045d3b76830897c9dab194432c853705c2) (q (ReplayFast.packedGroup 6 0x1c9c7ca8fe7139a1c4c5488ab7051a24e2004c17303aa00242ab800b0a422f245ca85270b762f841148a4d16b200c42fd83888b77149c2ab800b0bda15dc3938fe70e262b042038a1104022d62290c557001619d433885d10b9a15a429087270b762c7429385770bf62c522ddc31b062207a40f789f3019e0932290c00b1fce1c4c29081e903de27cc5a68407154d14865938aa3080e27bc1008b14880f00f4203901683ab002401186750ce22f7c5f58b650b9a15a40f48b3c801305cc0ea8023001214140b985570c5e002c33884d70a42249433385770e523e5489784750b7619f44e745bb97da2e6c4e68a988a430e9c01181730a42155c00582970b762e6c54c8527006a0e222ddc00b0ce219f44cf84c513ad1486317800b0ce22f3c33e85e1133e1044332837d0cd905ce0118ae681bf0da44c040098046002c33a86730ce206b406f80090a3e05cc330852117be19f43f7840716b51486330802300162d6c20387ed03ab17942f08b6482e706b433986750a3e00540e281d500460c2418b8ae70a4216ec14e817316b516ee338800b04f60a342dd87ed103e101c5e045bb801618c2290c00b04f6148414685bb0c6317945448b4315e22d722ddc671103e07bc33e82ed205a2cf2290c02300f62d6a0b9c40702e60232004c0230a7e002457585d915cd002601185430a7e142c2908557001606b40048bd117262f8c2bb87290e4e3e547f389cd0e26403c54b8abd14ea011c071806d004e024c5258031071d002606f800b001212dc25789948013150c29080df0046002c004857d97b206ae33b8bde8013162c2ab83810ce215dc3938fe70e6e1c4c80780090d32184c5618a7b00da06ac318899f0b76101c11a8a151f9e07bc59a41ab93360ebc2038a148013155c2bb87271fce002483940df8aae18bc01183a70702002c26884d7178a2e3424b852701be14fc2a18bc7179617642c586130aee1ca439386ff1fce06ac3898b270cd63f2c55b40df8a4e002c33a84db0ce6134433884d7035a147c06f8bc70452232c5a680310bca0e267c2838e81bf17642c5876d103e204c3188b288047037c20284410afa06b433986750a72147c01181d5002a40ec1c487f68aa71a3c5b240df8a72073406f8aee893326442dc898e81bf154c00580df00ae0eb4382872f0932033456b8acf1452079c38e8acb15d6181c7e844998a720734188800b0636094c5778a5509322b3a06fc5390016037c1148733081207340678aef14aa2b3c8d48a288e6714e406f804f0c0e11044f9853900160c6c1888671039a3f4450889ef049e08ec48389050d1e287206fc4a101be2832250d0f100b70c6c184805a81bf27ec2958b0513f6002c14b865d13c2281c32f865113ee286423d8f8a809f19d430385aa8017037c2508ff107764344005804f02c640ac56d89e9079a2b8a250c00b009e2b6c4f483c315ad07362ae90e4838f136c21682290855058e184831709ae18ac524847281bf2b9c027800b15b60f3c4f4405b81a208c2005c00b00ca013c06f806700d20c6c1888317049a12840b1895d00b629ac5908ab1168e2e9c11c8657038d016e0058081009e037c250895d00ce01a4032801d0cea19cc0d6805b0a72147c2bc81cc89ff197414e44a181be002c02783bb13e224cc7db831106360194034824d00ce0c243388081225217440e68b9f14d62c845a384a117590736188831b049a19c42e881cd07e62a8c5538ab314a62b04250c5eb0472244a1f9c4d106220c6c12686710ba2069c18b84d707e62d4452f8b1516b2157c16884a113150fce33885d107e62c8c52d8b330bd613fa1f9c4d10ce2174418881a707e629b453c86cf8bd608ec48943f38ce217442688311062e135c11c837f17aa157c16884a10eb90dfe11c84d109ae226c417891303ca046c2f58b6f121e2eec32c84a0839b0f1c28140df809e0c6c18480d115b6037c1e08ad713e20dd411840df809e002c032806900ce034456d83110636093400e86750ce60c2426884d7035a073455d8aa721e214e4118851f06ea157c2ae8aad09420efc06f8663156d07365658adb06220c6c12686750ce6134418b84d7035a07345398a5f0a72147c2af855d05a2128453f88fb14f10736188831b049a0c4426881a70cea19cc18b84d7035a2b9c29c851f0abe157416884a113162bba0e3c2d107e62eca06fc311062e0b4426881a701be2a8c0f28aaa81bf037c52d81e514c5037e06f8b1916722ccc24082ab047a23da06fc98b03ca2dea005c03d009e0eec18d8309011a002c1c1850b0a26070c0e280df01a208c40e38943119e2f145d383bf1721071e1dd808d06120c5c0e6865d15ce071c1e08ada838f0e0c56b40df87760c2418b816312ba073432e8ba700b72e441de8bba80170eec01e808d0636136c18483170016016c06f86cf0e863fc206fc4db06360eec01e800b00b6007c046804f06120c5c0d6816320ce05dc06f915717b606fa06fc03d0776023402784db0636002c02d816302ee405c188809d01821ccc49480df15ae0ef456d40df96922dbc0f28b2280b70344067809c801700f41dd808d029e013c18d830906220c5c26b81ad004e037c0e386cf01a2033c399827b14ba03ac0b5812717ae312c11890c506ea002c5a68b7303ca2c9a005c84b164228f45358b85151e06ac02d837f0015) (ReplayFast.packedGroup 6 0xfb44f940318ae2001c0188adb07da2d6a018c03107da27cc1c8817e87db0fc48418aee806300242918007001627fc0188f950e5215dc2a5892720f62eca0b7cadf0012001c0b783ed071b008c1c643ed800e080c5b6416f95be05bc1c883af84022d7a0b7c07b02dd016e02d8ace804719cc2a1829700450e365d786771769016e56f80090b32013c1c6803d00d60fc4067805b172e0edc0e1438d871a08044fd439189a2135c2b7874f00ee1d2415e8faf07720fb424d438d95be00242ec8549071905be2b88b5a809f001c56d4031800e2e14005837d175e28042038a8e8013001c005816f170a2ea429f8b47009e2e9c1d789ff007a071413d8031175a17940ff8b6d06fa0a345d78009151d00c61d789ff04e2085c1148a3d0062013c5d38b4700160e4437d86b10e7629ac65c81e916410ebe0278ba7035308045a3404f968e14fc0278607035227fc0f38b2108823f420d4cb4700160c6c18884090f7607345908bad049e08ec48285e9176905be0d68385161e05bc5c88bd10a7e29c45a88b2b03ce282c01e806b07e22d4c0e2416f835a06a4538853f1f4a0fc40b741a9959e05fe0f48aca804719841d740098a4e280428c8f950a021ada003c009001619d43398671035a05fc00385390aba10e428f400782fe001c0e383a70016008c1c781a917a205b45a88cb90bee2cac4c481e5081e2ddc1be857c8353001c01181c7134a008c00381c7071e17bc2fc8be482db19d418d83110ce217342e885690499008e0bf816d0016175c01181a90452291c2088a1f197210dc21d8b150402032c4f7443b83de07a406589f2886f28cc0f48a2e8823149c2a6901f1105008e0b685d7086e00c40bf800b08222d440118a7319722caa011c16d0016079c0f28a0b16ee0df4011843a886f017427d44118a9a1c3a0bfcaef000e071c208817f0a420e3c5e885e313490e3e33a908e82ff001c0e384110cea19cc0d685d70a5a14fc2d9817f0fe6457a0bfc51302da08a400381c70cea14fc2d982170aa6149c005898302fe0e3c7ca84368aa70014523417f8a7e08a401a8031144605fc519912f03fe28da21bc00b0e2210da296c007038e1824208c6750ce606b429c84110fe6147a208c5390cea158c2bc85ab0a420c6c188824f082114862ee89a488232cbc3678b5482db001c0e3800b0cea19cc33881ad02da2e4429c8521172616ac3008b951736104428f855f0af62e6433e89908a4305b45c88007171219d433885210bae17748d78b948a43001c0b68b910a72071c00586750ce606b4247c9a513061fcc2bd851e87130e2438344398b9a10462c287e687131ba421c416d800e2e24005854d02da299c441870b0e5a2d0c00581ff040217f45b489fb06fa24942bb416d8a9a001c5c4800b168607fc10081e90bfa2da44fd8b1d00ca0df481c8925173215dc3938fe707521c4c23c847b155a2e340b681d38576074a0d4c0070c2105fe33a8673035a08a429f8a470a3e15ec2d540238a4e14b45ec4009800e2b7a000c7290e4e3e547f38000800f00242518023074e002c339800708220e245c88a0b00ae123c2a18297173a2a5431681a902be0a3c0bf8e2716ee2f740f58fa31655123e01183891722001c505800900162f6450286f70dfa3f9c7d88751091e2f7455d8fa30ae50e26003838913f608045a143898046002425180070ce62d6c1c48543052e0ebe1478b9d0c590e260118009000e128c1d384110a9a2d6c293800b0ce6135c23783890a7e44bc1d78a1513e627840f48a010fd627bc7ca91990e5241f450843af8ce208045ae87e10aa6265a1c4c007071228541008b5c871305bc33b8a1d0cee08045b2416f941a08045aa4007804605bc14b837d15ce0e240038a8b03fe2a221c4c02302de0df41c440078016008c004816f06fa2b9c2a686ed0dee3f9c37580070a420ebc58c81e9168114865768b7e800f002c0118009007a05bc85c827b15ce153437686f71fce1bac0ff800716c207fc0f683af1629001e0b0847b000e389a0b7c02302de2b9a203d12f051a14fc02d90fc82df1534004800b02de11f468086ea82df05bc20384a7959607b45694407880e2a8c0f48aa6880f00f4005831b062219c4033816b011a113406780d1049a17442038a2f14b62c548d48b32880f07a4567417388f62ce20b7c009094605bc011866482df1534004800b20f63e8c0b786eb02e505be004800b0e123ec40b783af9f4641ec0b9caab03fe2a9a0b7c47d094d0026004817315a607fc5674009801205bc57a41d58bda2fba0b7c65b0012008c5e28bcd0a9a19545e58b8d178a149c0058bcf02de2a445008f950e5215dc2fd8b4c82df44bc29f8677178d0026004844d0a4200240ea8ad702de175c2ab838d8016149c2bb81ab8e523e541c6416f8046175c317816f080e19842ab800b09ae2f6450586310dee3f9c1d784790d3211d4897853f03562f4234cc44f099518c6296800b206d18be573800b0aae149c2bb87271fce1c4c54e41d58012175c0118bc50a4207545038201169914862908ae28b77056c523452182e6148400485d70aae008c00585270c5e175c2ab800b040615dc3938fe70e2616ec4f4462f8aee1c9c7f38b5b0e26101c55545bb880e2a72290c02307132e445b481ff1685075601e8b8d0a4e155c00584d706fa11bc5e585770e52))) (q (q (ReplayFast.packedGroup 6 0x15da02dc00b000e3fc4147804b149e0fe47db806313e2085c338807717da2f94292805a80ef178433e8447133d018e00389330046158c57340238012001c4f8896f0046198c5dd40238012001c4f8896f0a0500260038ff113e2012c1848317086a008c00480630802406c2358fb7053a05dc046806501660362031c00700c6002403b85711fe218ac33740638012008c003854509ae013e1be804e8013134400385450046127c7f684d7126600242b6849713e2434403b857121ae19d41c186731fde2bec51689bf00c62eb45f4847b1791018e03b80070a8a008c24f8fed21ae24cc004856d0cea0e0c3398fef09a2135c24b8a2d13e243442b88afb137e018c7f8800b01f208d427e40f994ca244c12f82e912d9018e5a38b6108f62d32004c00713e2434403b857121ae002457d8a2d13710026003854500463fb403b848b09a2001c2a28023093e3fb426b89330aca125c86b80770012151c7f8827b13e2002c031837d094d018e0318be316ba16a407c40638a4a05b42fe80f90aee16a43938ba9165e37b47f38063205105b65a38b1516c2058e031861320523fe430f40f98bfa272c0f48173164101de011800700ee100c573407780462dac00389331fe227c40258fb721a201dc21a831b061203e408086f9011a0194034912907e62a8c55581e5154d03e618483170c560a7203bc435000e43447db802316d63fc42a289f100960c6c18484d10622135c1be912f08e61b040bb808d00ca01a4894824d034e05b40b18b2b16a22aec539837f17a9008e003802300ee03e434f800712662e9c2b18b4703ce2c8207cc077004606a40038ff100ee06b42a28a710ae205ba011c077086a19d400383830ce615140118fef126615b42b186710c1e03e41008bd517ba2f7c2f580a281f310d4307867116a22d645b08b65145a028e33e89c680ef10d40048a0d04520372011c0071266151403b802313e61c6c2f58a0b0aba2842011c077014617f42f582cf000e008c49940a380ee001c4998ff1014605bc5a840a38aba2d642f38b6480ef002c03b8b1507123f5203bc00b000e24cc03b80a301f2008e2ae802281f3015c00389330a8e002c0f38b33075a1c1c37489de81470c6c18889f313de282c2ae824f142208ec481857b122501de2b880071fe205bc5de4009801205fc03b8a0b13e606ac0bf800900ee282c2f780070b3210d44998545070619d433986711fde15b43058a1114322f044e34077800e01dc4f8859906360c24118817f086a032c308816c80ef001c4f8859906360c24118817f086a01dc30580070016263c2008ff113e20e0c26b81ad0166028c04180f921ad05fe00389f10b320c6c1848231001224cc2a3800b0ae22c3c2ae8563051605fc05989ec82ff27fc4f98a1113de162c11d873d1fa900262cc800902fe10d40038933038e2c3c2b3860a838f001c4998579000e27c418d8309046201ec21a841301663eda0bfc00900f6166421a8007126605fc34f828b0702104c0e3438189a2135c2af8563092e0e040f38b4d168e2d8423d89be8703134426b849716422c9c0b989be859f2d640f38b32851717dc2ee8b510aba2d620bfc00900f6166421a857102fe071e003854509b6135c7db90d1085e2d6c38a804e82ff15c4004807b086a001c7f88545035a104c538816e809f44bc239400982fe001c4998ff100120ffc027856902dd05fe0038933009e15a400483ff0ae505be03d831b063a0c445ad8201051501de2f785dd17a9013e003800907ce10d41ff807b0b3224cc2a389f100160c6c18482310c16013c2fb820103ce2cac2b68b5b0e2a2e9c5ec8bd517ba0e0402b85290b16184c1d688012285013e003800907fe10d42cc860b13e20c6c184823107ce01ec49985471fe2002c18e8311168e2d645a8838100ae162c2ee8523075a20045ad828b0e0a1c542b6899d0dfd00262cc8435000e27c426d8fb7016610ba003c009086a001c03d804f161e05bc2b780771f4a0ee425b841482df001c0278b0f075e15ca011c1e71655001e0048435038e002c33a8673035a008c29c848f000e008c5878b47001210d40e385d70bee0e3c5d44023809e05bc0bf8022835707a44f7417f82fe2bac1c286750ce606b429f8a710a3e159c1c6417f835a06ac5c9853f14e205fc5a141ab8016152400485e30a4e15dc3948f950d4206b457582290a7e29c421b402382de0e140048435038e002c33a831b0ce60c4426b81ad17a2282c29f8a710a3e2d44595856717aa093c11d890107ea07945bb802308de24220b7c16f03562b9c01e8311062e0fb43a7840700d60fd4167808d202e05dc165440787da01ac0d68a710a861d3c2b783b9211a134426b874911cd0fb600485ef0b320e1421a81c7001619d433984d7035a0e342b3851f0a860fb4237861113590fb603584d707ea419c23a8984872305dc0464031806224b21c6cb3303d22d620d5c0090016282c4fd8523071a06ac66c438d9416153c2a589ef143201dc81c8b5a82ff07a458e40319f2a00c20b7c0090bba16dc2cc8435038e182c4d2405b8f7e1cac2ce40318e523362004c00700162b7c00485990062016c0b78ba71722282c2958acf01a216ec1f6416f961e12844ff405b95be0024003805b071a001c5b6800703fa2d1a02dcb0f15ce00c602d8adf001205bc01885f1009e) (ReplayFast.packedGroup 6 0x1dee32189568edb01c41d94763888a13da3aed10f097a1d8a3a8c127026215f200ac0151ee51d2600a8ae48e87005453e473d802a2ad2399c01522991cae00a8fe08e5300546634727802a2c2231dc0150c751c6e00a8cce8b9700542e54715802a1f92388c015163d1c3e00a89d28e13005440546ff802a266237dc01523311bde00a915e8ddb005451846e9802a2882367c015144d1b0600a918c8b3f00542cf46bb802a3e7a35bc01522ad1ac600a8a1a84670054119420d802a083228fc0150a3d009e00a80268d5f3ebc287841a8d4301ac845469f85da3efa0cec073033a0b0c7d04699807e0e7a34bc2dd12bd193e01d806701c605247c981108c6f158c5984631a14a1bc2317c0690a0a3f3a304c9c1121e16e44df44998932240a23ac4cb0cc211d2303c2e3091d11be22984ad08dd092600a835b041609bc1248b010316338c7e6802722ba413a2ddc313060a0a622cec04b13e242cc849458b9c32359a2bec015014a23822b9c015015242122b6cd03181e0544677455f802a18dc01380a10215155e00a853f2331154e00890108a9f465c2a78c1903ce35f22a7c20103d2302a175c2eb216d0ad6063812c845f031c1b08f9c838f0d8488341a989d206aa00ac7ff056a08bc25e80150fb20ad40d481c70d22201a15ac7ff056a131425e87ea8a57138c3424519817636045b14513815e08aa285c44d150d056e34b815b03e207d40ee8e5282b714640ef8ba4804717a46eb4015802a1ffa00ec52b02b5005615a85130a16007400a837b05ea198c17781c50045152e1e383e118c5151e059842c8a5b0d740d1452986120de2291cd9506d236a2290cdfb1c0a079c61445199c82078c73d450394ee21aa280d1150ba913f670884fb9c7207a470144a798e6129c64044db817633520d5c0c70355071e0e3878c89a70d0c61344a78782327a250c0c71169123e4358769233909161778244886f0ce421b448b879e31921f9c36307e511ce1b28254804740b47f2400b8046002a235ce3f1d9207747384245848a449a234c6590c2110f60039094887718ac2618a34887302bc06c4437815e3df2213c10b08e910460db82651c09101e1308b3a87f3161404643f38b8e094a1f6c26f06be24521d7c3c318310e3e7068e0103ce30c21c6c35722d50e262c28610870b0d7c5a5438389a613d20e3c185038d0ad627c844b05690ade0fa81dd1cc1069e0d38e96856b1f9c117c22f056a0eec89982b6845f1f5c117838507060e241c783af071a0eb41df8da107cf0da46c643ad9b3e0da46c5438f875a0e3a1d7c3bb056a007482085130a160e0c2c3865f089e11dc40743ad87ae0efc1c28dc2871f0e141c18db5079636ba1c6c22f070a0e0c4158dca871308bc1c48385077e0f446df4389870a0e0c1178db1078a36ba117c3890a160eec289838d0b0e08bc22387f2845f0eec00a801d056a02341178d910a16071428982f7071e0ef4003838507061abc771909503ca397a1c7c50b002a144c003801d07062e2c768909503ca395a1c6c3831b660e241e08dd887130e146e0422f870a37041c18389045e3abc1e08e88845f0e241c1838f071a0eec28585130b0e0ad406888cf088e08bc3d5438f8776142c2898389056a0e3c06888cf19650e3e1c1838d9d4a0ef474443898776144c2858389071e233c1c6438f870637641e08db287130e0c1c4838f1bb10e261c483bb0a1607341c6c015003a0ad41dd808d0a260e141c1838d077a1aec1d681dd05e240b472b438d8a2600746b381dd03e2397c3bd8ee287130ad41c4860d01a208bc1c643ad9c3607c4768438d871a38c4657821d0f5d0e363d7821b043232d21c4c383071e0ad41dd85130a16161c1c491b107190e3e1e081f51c350e367178f4f1ea2086c2ef87b687130e2477f83c11e750e261e383bd1e150e0674483c31d2d0dfe77983cd07c60f6477a42cf877e0f2c63442b5856a0b3c1e683bf070630421b9c3d718f10b3e15a82cf070a0e0c1ec8dae859f0e1460942b5870a0e0c6d98dc10786305a0d5c3611ee106a60d483851b960ad41df81ab1bc10ade00e801501190ad61c283831b7a0ef46e5428f87b62de2145c32f06e506ae0d58dd684af112c27c41d5865e0de20e3c67109c63dea0d5caf709de2be47bd41a9870636f20d3ceb7090234da0bfc2b7056905ce2c6858f04a505be034904082db0ccc88a40f989ca13d2044ce35234101de03b8d0708fe372203bc47d08f63442031cdd91b2207fc6d2402383ea008a02dcfb7016627c2011c00b03f239da005cee503e23a9a004c04b000e27d486d400780122b7c01180071fe2002c212862b21ad008e0038ff1001627c418d83090c56435c21382308017002c57180071fe2002c0118545225e135c239843d21a20ff44f482f71506057c42d4023800e008c1fd800b0cdd008e003830913e2022418d854504ad002e0038ff106120c5c005802307f211a2011c05b0012008c5dd405b8016001c7f88309062e0ffc815864e8047002402d8023177d016e005800916de001c80d82031405008e2b8800b000e3fc42a28309062e187414e846b1fda2d6a005c00b00122b7a005c007004619d41c186730a8a3fbc7f8828f0096293c0058be117d619dc5f3400b800e012c52780631266008c2b6854713e2085c005805b1bda0754291859d0e56)) (q (ReplayFast.packedGroup 6 0x3082401c3d90a4f198c6ef40018002149a400c63d04ee0b2a3ffc00d07651fe604a841f070d1fde008800d02911c4e389902514011fd601e90788e37062435b8ce288673fc4219400b8016359a366c4470d99181e176871a8b5f253c588438d8b5e0852191c3230c0d0cbe197838c872700d41c942cf879a0b3a147c3d3051d0b6616c90428fe3001c86547e9800e425a187c2f1061d126e274849a8f6300443d8472388161c8a1f6c2ed07d906e614181b88e2b0c3438a47df80e22c0a3e7c007215d1f2e29c90308f8706bc53845a38b4629423dcc3f121050bf61a382fc84fb0ca413e471b86b61c6a143c007050d1c4617687108f6b28fc61d471586361c523d9c2770c351eb633f86ee84ab0d6412a45cf836606bc2e747a581662c4a3cfc1b1036619c41ac831e8f330cc489982f50fe5136e3cc84da8f370d8c18f4799836206b43cac78b0a270ce4289458983ca07c470144db835e0aa43d3826b04be1ed43d085890ee21e543dc832709b606641ad82db0f4906660cc919c89b706bc0d8824f049a16dc26d45198a322d8c665823b198913f60d784fd0f2e393c0f18ec08f2f07740fa8e6c8f2706bc0d6852103ba07cc61b4771835e06c43b846038c0609423c8c2f11fed1dc61b187708b9f431c17882c888e7138400d802508e6050c24e84490b9d16be27184c70f2244942d74791802600940d684c7097a04343c845af8fe6004c01281b3035a12f433085ae8f23196c329829e8f1f13940d14761889e418a0ccc6ef0d8a1d840cc42ad9a860ab4765421d8fee32ac10e8ca50436329a3c4c25b06d506660cc8d7b22dd1e0e64b8d5b02a233fa3bec343067e1e623b8c5c7049d16260d781b106c21dfa179cce91aae0a0c68c42a9a2320bca153c589054e0aa469942a7855a0a9c72045899d020a9c6a04529835e06b424ace11092a3a0a179c21505e60d541a98357067a1ecc3cf87d10f821f24406826d214a1b7c3c889f90efa046416c82af83960aba1c7c5b70c190bce29481af035a0e3c1bd82f3065e0ccc89985890cbe3f922c4c1af035a3f9400d8013011a1e24331840308ee1e3a1fcc0130036113404642f385e60fe40d881b3063e06b4563821b15990bce1bd81b1003600940d9878305e60ba419787710f4a0c7c0c38795028616223c4c013004a05c4085446b835e06b42354783842a1eca1c7c3f906f20dec199838f0f0306bc0d6878906e10e3e3c18677035a367410d8d7286e30dc41c7477f818e09323bccfb31bf913f60d781ad09f91a1661f81e11c810fe60d681af1fca146c286801300361a141fc8d951aea1fb42d681e105f216140468c0c87f3146c28681af0026006c0ee81f103e6302c6bb8d7f05f20fe42d64685835a06bc7f2851b0a1a004c00d8d5d1ada357c0f385ad18121614899808c89e306bc0d68d831b3207746b743719b06078460f421589e20dc428a850d035e004c00d8025035a095c04686851976044425e913f0b0e0852342c25706e2004c012810b0efe1a143bc477f84ae143400984bd221e13e42668445074211c2342c0250026042c286851d0c5a1fa4009801b077601f404686848d13198c10a44f18faa0dc400980250f1613c408891790fe913c63c584bd0a3614347b6913f0f0216b42788a2b0f5913c625e87810f16452c3e1832706e21dfc40e84f105c6181c8ce88110dde13844f144f1802600941b884f1097a04442598f6706121474012845f030a146c01091790f3a139487f44f189e211143f84685835a402c3e245cf8a36145434485cf0d091e161bb87848f13197c10a47858fba1a3c3ef44f19ff61e6a10ac84d042a35f40f08d6a86e30dc427882f90fa913c68bb85150a1a06bc0d684f10116161c0ad44f1a2ee145428681af035a2e842c3844b22c50dc61b8879b13b21fe21b8c4f106860c9c26391770f0246741b882e104d61f2a278c4f105c21f0a278c4f1098e45dc3c08dac89e30bc4278878b12921fc23c0d14b06ed13c637786c50f9e04843fa8809088a45d2224c4f10a2a006c2248fae8b9f0d8c2e7476f9946345c7124377900a1a4c401430f82661c62163c30f0ede0b1c3c48377003600941ab81430f02046468142c78ede0c3c01282c7035e06c400d81b30f2e0c7c724879306ca0d8c3c247978ce22e0434887928f0b050c3c087850232072c6914257898a095a3c3c4b3227d0c3e16b87f305be1dca163c1850fe60b1c012801b030e050c0c28787030e0c3c3b9879705be0464554430f835e06b416b8b1715fe077459f42c7861e061c16347f3802600940d981ad05360a64315810c858f06bc00d802503660b1a3f6c7ed0fe50b1e16390bb05911fde10e8d6d0432365210ec21f043a357a3f9c1af035a1fbe6b08d7703ba36223f6c1af035a45646ba47eb8fd6300c6a2815d19cd1fae3f58bf702ae33ea3f5c15302a2315a37dc2530df609323f3c2cf18c51f9621d8fb715a11f861378ffe8f6f005c00687b68fb313943b147d786c2031c0cf471f822e16dc38f47c784b60db23dfc4c722951ede27287270186068224dc45b026e126a3d8c01f00321d223d7c4e310790aae2728f63002a068a153c2ab054e3932154cd41055234823d5c7b1036e1f1a2bbc64902662df2293c54d0a4e0f042bb409f843a027a3c6cf710602064a376c50f05da09bc28885050dd9) (ReplayFast.packedGroup 6 0xeec01a8ddf077e41bc6e44035800a36143318dab005b07946cd402b800636ec0158dab100600ac6d580051b0a01540018dbb005a00d40808cf502be013a01ac52700570734002c02b000a30840018dbb006e33d401a8d9b00a6333402880570e021aac03f81fd07b2149a02bc0611b35014e029802b000a30840018dbb006e33d401a90c11b920f0c02b807f0d523e54030c005184201840fe8daa80a700146108af31baa014c6d581f71ae2023c03787e900860372047c00501b50166264818280a70014610902f1a22014c0018dbb07aa00ac01b8cf5006a013e03f86a91f2a28040e9402b800a308401b8cf502ba05446d5902f1a21001601b8cf50ac62bcc3e78d71005632b40028ccd01b2000c6dd803508120f946f6821f1b361cec02786b31b921cd43dc871d1be1013e10f80031b7600d47c8873b077e1acc6ef86cb0cba06e46fa4005805632b40018dbb15e61f3c6b8853100d2158c01b8cf51972366c6f880051baa10241f28ded0e3a1cd47da8392800b08640018dbb0bd6001402c402b81a2032c666803900d23754015804f00b341646e4404f9a2201640018dbb15e61f3c6b885310ac62cc41528069006e33d41d383bd011e377c2058391009d023e03b86be80572bcc3e78d71205e00aa01bc563035e000c5798af5006e11e4047819d18421c8c0348b310076427c6ef8fc506b601dc07181670db20b0401382331ee2084426684cf063e02740c6855f052a3f7a0cec19d011f00dc0478c2103e610141f781ed1bbd07ce2b181f31bbe19746fa83e5102107ce0478c21006e11e43aa81ed80ee40bc0f9408f806e11e43918409213e377c37c8076806f023c01b81ed184210240b741ed800636ec8178d1100c21bf47d886631bbe0f640ac84a880c3000c6dd86630cbe377c5028df4806f000c6dd808f219235c401b902f1a220674610816f07760fdc6e4806107561c147ca8feb03a7197c6fa419d811e43246b88dd5000636ec1ea8037205e3444331865f1bbe37d40ac8f88811f36ac02781d31841013e57987cf1ae200ae6d581f11b35000e579800300920ea461083e91b9200ac6f385372056100c4f68ddf0ba637d40278d850ac61f3c3dd816f00d23f3c5988d711baa36ac04686f905d615dc13f83c500ee24aa027cd9b000600ac6f381dd1ae2432440e402b8056012e6b881f51b3500ae001802b052e37d2015c04b07760fa46e4854d075230842008ddf009e3444375870b0e5a0ff46ea802b19d5013e2a283a91842012c1dd83e91b921534001804915e62bd4071806702ce3ee4047804f1b0a070c0e28293041a0a2418f82c3033a29946668235234d013e00181ed009e36aa1f4c3a918421ef41f5804b1bcd0ea6001809f1bce04060808d71219207ce6d581d383fa366a0e6c1eb1b0904060f98d9a813f08046cd405b901235c2025c003009636ac0278d7103f6078c610816f1b09013e2a2912e8097000c024820303f207b46108d711b0a1fd42a290d102020712001c0031b3500be0bb9078805717e46fb40099f4a3612001c0031bce016c6b8802b013e37242a6802f08f200246ef83cb00960ff46ea85fd039a0ea2025c003009e00260178009199a00ac032805b1ae2151402584011fda12c4046402f8006379c02d8d71009600ac0048ccd00ca00bc20081b583fe204a017c09f0056016c6b88009199a000c0da83fd1baa379c2fe8dc91bbe0f2c2a6802f1a22284c0e6c70b0e5a33ac6fa837d039900be6f3802f039b07fc6d5402f8116074c01741b58006013e015805b1ae2151402590d1036a013c7e081c4836b016c6b890d1013e37240018de71bbe0f2c0048ccd005601942a2804b08ca37d4292866b216207140468d1104f6053c34e409f8056000c6f386a10ade00ba015c02b1841016e00188068013000c6f3800903ea35c2004c545009602ec0018de715e600ac610809f00d2002421e8dc90ad201746f885e5047a016c1dd907323521c1c6568739045216f46f6405b9f6e016c06c8375088e1674489409f8006379c017c1e91b0900ae00182011bcd000e6cd80031b921ef461083e9101d000e6cd81b5199a33d40018dd5219a0fec656802f005627b47db8c2103e635c2015d0cd195a02441fd8537084a37b404f86ad0e6e07342de8df0800706d4666805d1b3614dc67a8435000600ac1ff803f07461cfc6c281dd1ae21f2c3d4862b100a37da1ffc1b5105500ae1d38af30776100c1ff8c211bbe00ac0f3815f1b0a01fc3538fe7075601dc039902f0fe236ac0f88d708007366c0da8ccd19ea37c440f83bb08060ffc6b48c211bbe000c0af8702903f06d421a881f10561cfe01f89ed0e7e03640348563035e2cc404682f10ea205f2415c43501b5207e6cd8d8503ba35c406d80d90806016a402cded0cee37d20dac1b500ca01bc6108d8503ce366a0dac1b51ae220146ef8d9b15e61fc46c28663103b07946d54813872236aa408cded0cee37da402cd9b036a35c44028c2115e61fc4407c1e71b092016251804b080602343e590d105ee18ac33441b59b3606d46ea81f3100906d640481b51b09202e65c8df0836b366c0da8403101506d64078ddf1b36158c0da853703e630843de80cb13da161c6e48cad0f4a0f1410c88da901f366c39f880b83e63082293c5271b5520260ee8d9a900f07d46f34805819e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c37f404780261bda01bc0130dd100ce00986ce8063004c360402b8026167a013c0130d75009600986b68043004c28f401b804e004e010913300560084154833123261664014879f0a361454009801b00620144012808d0a02142a012c02105520cc48c9859900521e7c0158031224e1f440288077002606c401281ad0a260b1c3cc810b0f02187402f85850cc63de423b880c80630084018837b004100ae01082a9042e136c6ce4021835e06b40198021005616240d781ad1c2e077472a402b808e06bc0d6802102b600cc02780550eee00dc3c2858500b61f4c015807d03ca07c4612403780660084023804f00aa06bc0d6815b00a6012c01b87930f4e016c13385850fb900de10a81b1035a144c19a803680ab008402381af035a056c02a91770a2a14342c3844b20c501568bb8784809f06bc0d683690fdd011e01987d504ca097c26d804f0f81008602a87db00aa011c01985150a1a14740d9821500c219c43b8836300421f741c6826707061d0c3d340618f160154019806109b613f41338663227e1f72030c215066e146c28681b1035a1e14289912b0b66113c047878480ab011c01981af035a099426d804f042a1e2c0108377089e01847f24021802606c400d80210ce20d8c399404f9a761dc40274047806606c40d687d504ca097c3ca87a080671fb407180330ffa1904029821509660bdc23940338fda038c01985150a1a06bc0098025035a027c023878509fa2dc402a865f0cc6161c201911f0221027e3f6803305e20bdc04f82151a75011e3f68033035e006c0d68047167613f482090051a75011e3f680e3008e00cc0d7801b004a06b432c86630b0a41045b88d3b042a1384176814308921272025c04b01c21f32071c7fb0fda011c3fe821500660bb417b82d30faa1e2c3be8107064e0dac37786c50f3a04844358774811f0184308405b8a2a1434009801b0b0e45dc0464047806606bc0d680470a52056c02d8d3b009e014c2c2858300561be4813405b8066011c0d781ad02b6004c01284e5011e443c086805b01f1038616f8776811f139426384f4808f00cc0d781ad008e023c04f90270f0a34ec10a84e505ee03e427b866307f22cea04fc1af035a2dc402a817105f5023e0d781b305da21641ae821505a234ec32c84fc808f00cc0d78013003600940d6816921a6023c17682b9057e04fc08582151a762d9470884fd16e23b2c0238663213e1eac75c847b1d45023e012801b006605a48698fbd05f6015469d84b301f10156148827b05a606bc00d81ad1c22393c27e8b71086211ac297866320820fdc7658eb90776058c75140338ffa0154019801b004a085404782f705da050c0a490d3096644fc3c2408f842a06cc0d680e3053101560d681af00aa3f9202fc1af035a3f9202ac1af035a0154331865d0cae0a7c16682a7042a1f4202ac1af035a015467b8e071c8e34dc0f081df188e39e4047865f0776100c1fb8eb51d123a5c38986591d6d015667681ad013e345402a805f0cbe383202fc15501c219640d681af1bf2017c66b8e0f0ab2184c0914055835a34540aa8e0500aa0a7c70682810201027e04f80ed00aa05540b08d3281db06b414f80ed0506040610a87c880ab06bc32882cd054e1dd402a87d081db06bc72581df1cfd027e0d781ad013e0404076865f06e103b630e8283036606b40b780ed0ee505be17b80550f9104060aa815f17f9027e0d981ad011e100c04f861d050611dc3e280ed8542038e19b878a813f023c20183bb0cbe34fc74881550955023e28a850d0026006c2c3808d0cbe45dc17b87c9050613c2019c1af0026006c0d68cf91c2213f42948b710066197c32c846b1d960a0c29786130c3e1d1c3a286a31f6a023c04690b1029e350c07080ec811f0eec2018feb1d2501fe1a7824080a70d7c0294077836206b482b82a880c334ec33184f880b7004c00d8021042a1974331874880af0cdc8954055842a3dd43c540538c9a190c42c85ce80a3146c28a850d0a3a206c3478816809f146c28a850d0a3a1f6c34a881680970b6c1738774808f061419c8f7e806f1fcc10a40358ca60a6a018c2f5042900b6272844309ed00ae0d781ad0a421e4c34240058e56001200ec9f1008e11da004cd9d1846079c6c340058d762ec2001c60f0b1a1842000cd9b000a379c0018dbb00020f6c61083c11b9201ac1eb8ddf077600b2000c00900023082004c005013e379a000c0051bce012c0008ded0056361403480091be200146f38af315ea08a429f803d04e2366c65681c5087a089c11181ff0ade36ac6e4828702fe46a45328247199900266cd80051bce2bcc57a820103d207d40ff8c211b0a35c46d5803d044e0762000c0051bce000c6dd8d9b040207a40fa81ff0be230846c28d711b5600046568f91003a202c666400186fa37d400480051bce000c6dd8af315ea08940ec8df10a9200046e483f100623752000c00101a23752000c0051bce152400180011b7500260028de70012027c6104009800a379c02580090056361403480051bce000c01e8d9b03fe06d46d58ddf06fa42c40b7807708ee12744c9402d83ea06d401e8d7080130024015c0051bce07a46cd4005800a361402d802b184241346e48035000a36140018dbb005a43241be8cf51bea22dc500402d9b5600140168d84806b00ac61080031b76) (q (ReplayFast.packedGroup 6 0x7be6488f4f03de398a2a6caa50749152682e8ae10c5915160078a388a63021c041801a8a2f14ec28b85b28a5f14bc135825f123114be47e826112f904c6098812700490ac613686830dc20ac2294c5051f022a820bccbd702f1149e060918a8a4b10a406b451d888e0d740fa819f0a3a0362290d00920d2034a28fc08b20b5145628a89c48983246c0e58958832313040c8451d826a038228dce7b21ee381228ac5b91221143616e817c8a03412416844b9811612e227ec31304e61bea279c7ad06dd13c610585ae884b082c21244c384d636720bec3450de903fe261917f01fe08540be4425856a10921b6c08100350166045805885fb0db437786d70dba0bf226dc57f006d12c62e388150c7e2a82255c1471a8512a642b883f0c662142253c4e5221d127e2bf85a70c21119623283b089170cdc7cd80f501c6064a192c34105aa09b4318832488f311e42f4909c88f3365c2fd8de488e73c0479d83d9190911c67d79001228911963b6846488db45c41bf87e688d7312474583d91d5d11962b38fa504a107a63d784e312fe19c40c28f8703d213d483187f92305116e421869510a911663478691108d115e08e811b11451126108801a864b0c941a08788887b3f241c28add07d90abe13682ae83e7023c2608664835b07d40d680bf00a207cc01383030152038c03b84568877170c01042af868e0aba1f9c67106c62c04105833507e6451c0608123004a411439e443784220ffa212c361084910d6063840a844b089452042af85be0aba218c7a301a5102e1ae840b033d1096063840d989e1f5a205c1f5035a04d4071874b01a600ec0c74405818e43ec3eb9115060a313a201c4cd0c350b2e542803681db19b416582c90af22b62029c053063a03b21fcc1b704ce166c70543ef84ce1912110c1b70441041608283f907dd10062bc860e87ff0d6c7f943b78b8a0eda1fec339015e3df42d58339041602bc1af43fb830a0ce410580af00a6144c1af912d03290fe607b83f18182031400d429186b6061419c820b015e10dc148835f0df50fbe1ad82512316073c01340ed85da03b21f5c0d901b600e405c43e59f2e0c3488c83e487d30964322424586a6192412243e5866602bc289912310b90eee6878fe487570eac20d43b78af6183a1d5c595063d02de19c80b6848f1a4c123436b86d62c921bec5f706f907ae1f581ea82030d6c08042fd86ca0bf20b3c1670c9d03b619a80ec871311341c4421f907e0b5441a41a1864a1f1a09bc4e9043e02a43c6403189d204dc1d580a90142080401881a0875713a409b83ab075f08043c643ab866e040c0ca41bb807a00ec2dd81ba86d723fc83b82bb093902de58380b706d50ea62f88f48874f14cc7fa4397a1ae11b21cac03f007611c20f1c4590c961eca0d9c1b31c0e391c0f18eae86ef40f411841439c9e3b040f18e10827f0ddc0a1813e8727055c5f8416184160cc489e8f8c8297052c5f88c0f02c2305a1c8c5051c550e3628485110b0d0e0e755837d1e7e17947a3437d8bbe17c47a04377828630e21b8ccfd190605446a9436b845644bc1afc2310a7e08aa1a7c3e307ae3192163c2c71bd10d2e307860d0af2011a187c453092e01d480e42c78782372a161cf450bb23d22160c2c105860f041d742c39b860f6c60942c19b5e36d41e78c10857f19c4105879a8573164404cc09908350a862bb8fa5061d0a66150865505310ade8c2828f09163bc2106c20d013906c60d884a68557116430d417f82fe0a4401b824e855300640068110854f00dc30642418482093214bc04f1f59015631c8054852b12fc2794289851225e4347897a809b0e5c02642938b36238a148c6731f8503ae075801a85131a4434a89d4850f05646894283881a15ac5344281a1b23f5c0c7427f866e05a213ec75b04fa19e2124c8e9036e24d20f4ccbb1f0e061433884e312fe1ebc831914b0ff207a430b84de82d3064c7b3804101270d740b480931ec5091e1a282631ed6285a120c0e700e6052211ac5810c2108ce04786670afe40d4010422789860bdc21d8ad10c5615143348bab009e1f942df85a313e108961088076844708047b84191872a11047c7842c81e706448bf8303060202a405080f283db45e405880b501de07b210fc4e908a606140d08f710f1a00c4188905480ff082403f413788b604dc07a87e2842b049c09880e281e703cc1008061033d07b60c983010402067c3c6812b03da0182100c0c3017e006a0d6c1f506ba067c7b88135099e038c0d681f283eb030c8c441f3804e063a0f6c4cf0359076606181d883d701ac1db849e83d313bc65d8f87030a19c44bf87f908c507862228ffa83b302fc013917883a70ec41d98505001a0e820e6c3a108dd06e63ff839e836b139427b41b3856e1de20d8c1b11e2a0f0c79841b187b60f3c77e41afa33e1b0a0d6c0e31a3a02720cec0ef01c505be03583f7208105a627280770345058e2128ac88287050c62c81e11c25050e0ef81eb185504fe6fe81f71ca1004e0638250800b004c002412380261c6a090c0130f6d042e0098750820f004c155410180261bb2076c0130491038e009857281c3004c2be40158026005204fc0130695023e009872a80ef004c394406180261c9a02fc0130c75016e009860680ab004c2e5405380261c42028c0130e1d013e00987088097) (ReplayFast.packedGroup 6 0x882253c49b078e323a24dc499081a0f741e28c78881b0f841ef840c893315ac6ff83e3079a3c7a090d06b0241101e6f28c1d209a371a1fac4450a8d0ade1fa90a2843f087c41d8832851f101c15b828f0a9511ae504865488bb35546a883bd1a9510c622b8119117105462b7843102a2057c6854431982e05545fc440b8392072c1c288a6880f0adc20383d5077a31e2203cc6907923bd21d7cf611ebe17bc7a54381840242b2197c76322aa133c8a9420d8102021406880cf041a0db2131c26b04ce235a012c025074d076e0ed88d704c6233217fc8d111e620b447882d911a5078617f835703c10bfe2eb85d10a2a365c130891083c30bfc28a81e085ff222c063836101ce06a4205819f134645e4058843083c3175c090c5d10241076e12e826911f904be76290e11d81048608a8df281f703ec2af40e781ce157c0f689a281cf131c0ed81e113b20484042839f221a1c8453285d701ce1a3413187bf0ba20cbc17f90a3220204bc24d820085ff0bfc74b8cdd077a033c752432f9d1e390c2dc81cb12a50bfe1e883bf1d2a391474e80cf047e337a090c1db03c2276434682630242039c17f86bd1fa60c861908eed188d0c861c083d9079a3a1217fc0e703b61a3413182ff03c20484390910d08d63eec7db8c2c85fb429c17e8e9707c63a6217ec3cd079e3aba0edc68500fe2582073c98d00fe256c073832f131a076c16ec69d109d039e4c6832f0ef625140a7898d0d1a098c197902709ca0d945b38671221a061c2eb82dd0d162984869859301ce0c7c190869505f90cbe4c6807f0d1a0cbc131895a865f26342eb910d065d076e0ed898c865f174424c8d96833b0484272819d01f60eba17fc57503b7131c0f0898280ff445c4fe80c30e821a3488684e50bae01fc4bf87af05fe29842b281db0a0e095c197910f0a9207042c38407098e0be4337440790b21fdc046840680ff27f405d868d094e1f6422e89bb11be16e412e868f00fd1a36253868c8d3b1114831468da21a2432342c4c703c11a0e2cd88ea8ce716c44728dee82cb0d440b281968cdb141451d415d8ada2fe40ae8ce486e73e9c1b9466b8236047445446559502279c0a88a9a82f336a460d815d19e503f6137916d01fa253c19b81788c830d8c1058f69015e0ce43208aa08ca7157c17d464f8a6e14f430845eb91fa072c4a0437d86fa0e0c2f585fd1eb519361818b5681d705ac075464b81023f3a322c87b0d22225a0fecad503fe07940f881fd1b6a35e46b187cf1821190e03a8067081d0a1e61182871bc1190610590991ef918fe01b871504a518ee299907e8c731a3c45846318ce619d4010405580aa18b61b190ea80ab01548bd461f860241c230bc8d30c6623c216ac2d510d9184e05d8a428abf157c4454607a2ee26fa2afc885098e1b6a239c2650c8901c60388946869f157c1a7860708e60f54785460787c246522e9c8d7036e248a1bbc60106ed173e348817c8b9b18f43d944e78d2a1a444644497836e234a20cc3010345105e01580210afe182a09bcd9d1ae607746c340f7826e03da187c64109ce061433884530d7212bc24b841708320c3c00280270ace1a347b3411181ca04421a3c06702890b5e80490fd031d0a161958259036e08241a3826d05ae1b4c33b82848b970c0c58d45c784b2072c6fc45c3a1460ecc2dec07101a503de895830122f202c407b45af8162111c2c1806501b916762d487a5086a02cc859457b86b645f2251c4470b390d3e251834e886b10cc2bd42b5856a10d22d1c0ab0b5d05fe1ad817e8b03033c59b40ff85e203fa208c5a311350a5e2e385810b2e14cc14b42d585c21042159c26d05aa0aca06ac0ad0882021c06a45978b8e183227ec06d148910de0c5843688931f5c0958125056a031c1b08085089111b66a18eb908fe3b2a15fc67106c62c0419a80b308da338c15f446d866a082c059809d0b5e08c41af846d0035134e38a859681c3027407040a58ed2134a026c09d0a62110406b80c5009a006a04ec21101821064052809c81c3110429880db01ba031407044fb88823f6a236c0c509f910fe5c7808c812f025c39e43739eca1732101ce751886080c74c414382860dcc27d437f84de0ffc003829a86e71e5c0a142cfa2e211b41bf82cf06e510361e48f26876f0d8420640b7841602da1c9c313060a3dda165d19110310a9e0a98392845f0d840c3820b144a0cd4165822e846b10fc1db802b046a0a9a2ddc03d21b911262248c4a8b672cb42d985df0bca3d3a2d9cf550be23d42120c313048116be105833520890db6042836c8b47168c46145ab8c1a183c2d3c5790055168e2dc88c08b3f036489880dc83b346443354179842a05e207bc1ad03b203dc0cf8b4501a908d621f82348b3b02cc2d490c30f49165631e90348867111c05985a908661e922c8d007008200ec06945038686140a053c0b522f244ac0778303170e029a2c4c0db01a6111c05c4583888e02c406c45818b8e183a202c715049d0d5e1ab84048afb0ccc687457b888e446a075c08502e203aa28dc51b1c0a15c483490f5169d09d60938274814f006c06080a6826f076409b427d84fa1bc22afc34f0abd15de1818cd08ae70044006814c869f15cc1a784728ae70f441ee83df18d115be6788ce502b22fc22b5cc851bfe0f2c63a455f98ce320a2acc0490741))) (q (q (ReplayFast.packedGroup 6 0x8e6e980231b1d057e0088019011905561b8823502aa057c6014187830e00b2120c41102361822064c01f0032032211accfd19ce05645fb4233869e1054016422f912609ac43b4229800e3edc868841d0d71089601682c71b7908460a38ac51a71082e29e8fec838f1a544b581c704130d647cb888a838f1a3c4e241a983520eca0d8c44f016245e480280dd00760cba0d4c9470e620ee20c3c20918aa314c1e48ecc825b27c4670412b85da3382092c6290c4618fa03ec07d0059045620181151089031e20981b1005901de32783a280270d5c88680d51386031c092812d00ee004c1244125a21a03544e18077045e06a406387d7024a29bc3fb812b024a0d84063910d01aa270c3eb81a900ee08a40098f7109a2061c02b83371f3628fc245831f0f460e5c03a84fd01b61814226813b858200b2095c5890f4604ea092d10d01aa270c063851d109e01dc1178013024a0b9c6c4826511d50496886896a80ef443403b82b510f6443403b82b510de443406a89c3018e01dc15a801306c222440928f9d041617042e284a10465049629082d480ef04943eb81170352031c45a910d00ee20dc42288651082217c34882b280ef44344b5910d01aa031c45a89c300ee1a443228583136901de88680d5018e1f5c08b81a9116a270c03b8583136a031c88681a901aa270c2c1894d135e0b64498407790de21ec44b887305662252009c361018e3dc426681a90fae443406a89c3024a04ac15a82ed0a3a0aec2c880130efe124c10582110a420fac4348077089a180c30281c701a208720e3c02d01a6011423a82ce8257443409280c703521f5c06a89c305f604ac02b8f9b147e122c3d1807509fa036c302844d005a1ed426582ce82771f5c03384490352443406a89c3011a11341b080c701aa270c0928229044a0c140e38c4f049a1704176805b053e16ec162813b030e1fa4333422984de0902112c0d5138608bc06383611ee2036c06c84d100722f5c033848b044a04ae06a89c3018e0d846278305024a1fdc1208a6f045e3dc42c484cd0f4642c422680d907d60e2411a82290c460a6430d4125818e11243eb80d3024a04ac071855e82eb103c147802d90fa00b48b3802d055a26348898f6d19760ccc88a84f91f2e0dec0ba8353223212f433182a91f760eea156c2ad131900b6016895a86470c8c2fa85ed1b250c8e6ce85f11bd10ab61568f6d0bae16c41918def0d1e2642191c59b11b10ab601681e912b509ee2d085bf0c1900b64c6802d04f61114271910f130909ee4c69063005b26440168693098500b6016898d0f0e263a016c98f131a44fc4c6898f055a09ec191884f005a2092191c98d089e0b9c19386910d0236b42db86630c1d09ee13d8849055b26348bb898e854f0ab4727427b90fa3db4153827b05ae1a4419190bd07050a9e1738691064e123c4958057130d05460a8884e82bb15b4153815c884b0b7c48e440d899e13d2201c2e705ca248a1fec54d14d10fce2a99014876f04644a8438391023db446e437d8bfa3d721b9c3a110e20e7a133c26707060df42fc85f31d750d9649b81b711d50afe1f982bf06c6168c3388b0107e23e742e483fd1109025e19b8f6d0062061c1b98671204e22d41b282571fba1fdc537809686e7015c4a68f6d065a13ac1b9432d864e0cb446b43738062015c4d789650b9e26d212bd02700da22d212ac497123d09267ba84250892031c1db80db01a60c4c1828211088e3c7209ec09b063d030e27480c3027903ae44c90a110d1020604080ea8363126424d840d094e31da044d1330a2a0d541bc830506f6443487d8257011206c41248445089e213c12a901302a2196c25e87af0a520e7212ac3a1073e15043ae424986aa0de4182837b04ae43ec27c865b0cc612f43d780dd008a3de41d186110a5106c601f843e81130dec12b835506f20c0c0ea91371f2e443487d8089089e44fc3c3846f0cb6198c33084bd028e119430786110b8a06c4427887f051e162c5988a9f049211741e983c71a8d0926124811b023a22920d8c763080600aa044c35506f20c1489b90fb011211143b1902320c619b41b98aa081130dec28a835506f20c1488690fb109e0224294825521d6051c32d815109f62cda044d13706aa16c4427837b04ae0de418281d51f2e443487d81c10a8e12cc33184bd028e119443f8089166e032c2c081b10aea11742188457129506c610e88ec811306c4044854922260a3a2a4c5fb0bea3cb478883c31931151e1aa884f0a2a0de4182910d21f613e42c08151222e051a28ac35506f20c140ea837b226e3e5c88690fb021e44240a38257097a119489a913f229613e4222884f0b6214a42ac90610cbe160416788a11a1a0a1a280c5e70bfe17cc2fc8d971b2a1d9c6c944fb89f2033c0a844a18fae3e8c3bf446f837e402401e80dc87f30aac13c8144875f20dc41683f910c50b8e121909085870d6c280427d8b1a18942ea41cd839a11bc0248f6e84cf0ebc16185dd0bc63d7210bcd431d72055467c42099d9e3b6c1e18c5683c315e42bf86308357382446b41a185c60d04104827d03410356133896b0d2a035413385d70a5e367206ac0d511d6067e7b6888a822b0b8441b40d5842e222c13385d7094204541b080c7033e06ac33984cf03c207b48bc8057016213ec06a8ffc84cf4284445422184ce) (ReplayFast.packedGroup 6 0x63c3c68301017e041c01d80dd0896069403e8c0c834b3db40c784e50f1a02fc0c98301020e00ec06e844f0b620b5c10e818f09ca1e3405f81930602041c01d80dd089e3db4476826105f9059e06580d1034a42b40b38f66835b0c4418481071ecd05f60d8829281e73104621834f1891030e0d689b6812f44ac00982b32142095c0fa80c3065a025c0798f751a1e3f8c6af825505fe1a440be88ef036e24ea17fc8f3036e24f204bd0a1065a213c04b8d0f05f60bfc4798e6712790bfe6af8255109e1a4428682ff1cce24ea2aed0a112d5129627290a105f60a3459d866309e910261c18371066630346c989ed1b1508361068605094a08342048605089b15742c390df021209a2106c7b9041a113422584a5838e37ba106cdb71bc60d3c6e240f1876a1414851806b007a43bc0e2808d01e212d4206820c84cf182c13389c284c7098c4e143b78ad60edc25283711ded15ae7868f4f069e3ca22b2cdb706663712140c2811b61119e2338e8688931124784454d8bbe3d6479b83331e35152e2ef8df28a933a4c75183331d71151e7aa8f3306663c5a2a2ce8d1d360ccc758454187c2305c6de83511b810f861f0802d070636ba295ce9d1d1e0ccc75945299ce639d41998e7885270a4c781443188623a5a233cc4506a23a521e6c4e10c6a13d2149cf2106a2321a140cc1506a236fa134c52b0c5a2b820f4cc1106c236ba0d8c1b106520d8463541b19dee0ef463d41839eda06c44749119030606c40f48f6d125e15f41f741b1836225a20f4c1b122ce25a20d8c1b1088a26820d8d0031eda060c0d884bd07ae07a413488e883d336446c783571b1906c61be89a8830707a44df844f22c240140d88281030626c434883cc83070a4c0a789bf12d245840d89005050244fc65d837b2232198c1549041030501c6307807102e90a4e30382928307113c0c180da852721844279161036107a6233869d1eda23a47b682930ec216c40f4896304d23652233c761223a272a1cdc55908ce14141cd80171f5d148660883bb18311476290851d077a0eec62d45219d9e315c1e08ee48a3b314c18f8ed28a370d447984515877a36d2281cd55077a352a27ecc9106c23ca227dc2e5124113ce1a88d4e86fb11148bc80b106f913a6274832906c231ca274cc81077a3bf21f5c3eb1e4632241a88f0489b73c3c77c838318d9133e26784db06e20e5c64844db98f60c8479444cf99323d3c1c18f2c8987306c6db83511b8912c62cd88de827b04f426f44a7894e31ec648833318d5129e2538f0d07063bda253c02d06a23ca2252c3b71e210fae1f58efb06c231ba1f5c3bd07d5128660e8dc707060e5c1a88ddd1bca36e425e918e8737141c1cd841a881f103c60a449b982e0dc460944119832104460b44999b7a37840168c22892f36f46eb83291b95124e86c869901b90f7e1ef8e891d4a0ef4623447d8c921a7a22bc45708fa36d41948dc288fb0eec1ac8dae88f71b1452188be88eb0acc47e825911ad11ce2d888e51d890aae32c865f0afe0aac01b43bf836e096428d43b7877e0ccc79640d581aa0edc45f445d9d263a8c1a88c5088af36fc6d8834f1b9d112664683511e4910fe11a882286fb13dc3a984f922aa10b402483d285bb17dc1be409d90ae0b744294027813a45e42d780268863311c1a88e88884b0e0c1998c4086cb0d946af441f868a2712139c2730c460b2a209c5ab09b6104a20ac21f10761092209c1830c1e193c01b4411877e30421f0cc130666304204ac09507c1103e6e783c11b610fae63f832919110f8e01c803d0c990f8620f841a87bf0f7c1dc82c518810f7e622802d1d0d0f7662883b91d590f6e27086b8837312ec0dc43d9801a0e8a1ebd0a30eda036a1e6cdd71b7a0eec19483cd1bd10f5634788aa847f1974165423b839601f45fd4239847e08ec11e82391a5908ee65e823b198108fe6908d3d047e32fa1e9c4bd098a45421e8cb751a850f3e6958d310cee34ba1e6c5611b950b6e4b582db12a10f2e4de8503117d0f262818954878f22742818916861f2084882900c85f30c3482f861e810302042af417782e2370c6ec83331b6905c60b88371077e36ba0b8cdc1069e36ca040c2f702e23d9c181818f02ee034405090a901010bde17c82f6836706cc54f830f058a396474581dd1c390bde17b86b10abd0f167238e450666390a17bc96b05ee05c41e2893122f2157a1e2c2f720d211cc475402d87b200b21e1c57500590f061ed802c877f0f5c01643bd87aa00b21ddc3d300590ee61ef802c875712940164397879e00b21c1c3cd00590dc61e5802c86c30f240164359878e00b21abc3c500590d461e1802c869f0f040164333877e00b2194c3bd00590c861f1802c863f0f84016430f87ba00b2095c26f025505ae0b583f284430ca4110419d81de067207bc94901ed0bf634680d485b3180431d407f80fe035216ac35109e50b3e1b184b0858f00b41908fd305f90ad688b82b4858b0f4401642c3828203140e782c285830fc483242b5934626dc187888a8567099412f88cc855b09ac4e140c98a8a032408641d98c5207620e3c1c71385069e0d3847d08f6350214cc4bd09de4352147cd35034e11fc75042498756137a11acf870162213a0c1c17521d2183a033c067168a40640a2414b8306052c427417b81ca03a40a8c17b02a1)) (q (ReplayFast.packedGroup 6 0x7441ad85990062021c33c861d1356012c015827707f22002043c0310eb21d7c352836f0cfe0b9c413402fa1f625c487d804d03a2165401589648043459458590fb12d5000e02690fb22ca0af417682bb000616143318021005e04f48b481ab03da06dc7d290530ede25da010c0030c02197c33185850ae2013415d82f105a607440e490fb041e00bc043859500423e940158477109e27b40aa878307720d5c6404087865a25c4130836f0de61b44477885b00fa0994102402f87f6222a010c1051115000e17682f1009a07448b290fb041e183c0018cb9005e41d40438595008e00842ab864f02ea047c00285d2810f0134107860f19720bc487d9165000a25c2017c04d041e183c1218cb900060aec17682bd03a21664014802f0cca414c29d808f0f8605fc44583390b06145a017c04d1972073c0e8820f0cc212bc25b81e30b4a00ac56481751c2a00ba026c133024a1634300813f012e0b0c02685a5010e12bc09981250b8a025c300858d027e013416185a5010e19840f1802b041e2b2422b408785da083c82980c720a242c401f81b2809b025c09981250b1a180409f85c505da0d6c10784b703e619941a0827705a204e40268233010e0b04298404d85da0bc4107871708523fc4026827f0749025e87d9165026604942c68601027e171417682f106b61664014820f006213b404b81f302860084318827705a201b430a866107fa1084534406d806209e41fc834700da14943214143841e127c29f897103da050a04bc133024a1634300813f0b8a0bc41ad820f0062119404b84cb0b2a00843278456812f1994063853b02d6008413b8096827f083c324865b0066193c29f828303650496099820f024a19643074125827e0d6c127831302660bc410782d1024a183c1ad865f03c60662092c251018a093c1898031028a03a4092865f0c36066209fc20f080104ce09986470b8a15ea099c35b027e04cc0ccc57f0c021012099c35b027e04cc092413f8c7a421a099c0370a7e056a092c20f0c1d04064b58005800a271202dc9b30b3d006e15081330971001600283270036270c12389108037006c34883270d020b9c429401b800a222c07785b71346006c66182670b32016c4e889b680b71a44488885311d624dc12d81a08037006c48884350866097c1b2401b8b0a274419b82ed15fa128c8c782730b4e1b32002c88b01de0a3400d835b0d22107c193836f0dde41b410386f10daa0b5414882ed000a270c475859b044224da002c3270d220b541828199039e1a042db800501623d9c06b850b20810016193869104260d6c34085b70a4e06640e781d1109e123c4d780051355006e077829106b61a440c282d30cfe1bbc5db811504c60cdc137810100b60ffc21b81250f622f4c1c982cb0036099c38f87e081df25ac58582db051a03bc107896b064e080409f8dad05ee0dbc37780db0d8a184a146c031117d094e4b58b0b01de083c1008253055a03bc1078201051a0bdc53282ff02b60bf687782710a0a141c17e42ff84020bdc8788494851b0ab4077820f077e0bfc1e2858505190f1611989f116750efe15680ef041e080425d84c91d5a314418f83611d82158475142ad88ea03bc100820f04a7222c057c0af0d620372077c12104020ab40e389c3111613c4475859b1d8a16c433680b5225645e47d38301060a03bc1f88252855b0ab44b543998afe15e42d3803709a6105a100c96b10a60c9c01889c50d2208021c0c6110a9e09c47f2437f80622b1425543498c921d321a1c265157104fe018813e8683283c332433fa266214a192c52903be0f1217fd10505fd0c3e8c7827f807e09fa17fcf9914ca031a17ec5d504cd0b862378364859f446c6af42b3a27240ec308429786523002130c41f06860d0419f826111ea45944534293823a0f54335405b8cea0c6c18e830905da016c1bf428f838e098c239428d87ba3ae20cbc4e9089102961a180a5032d09fe02280dc84c300c444e425782da222a12ad0fb12b1092687d88f8841f113c22389a2840327144b589510d2e22fa0ffc26512c907d617382d483db06ac1328d5f036e04f20d8cc0f0cc6305a0d3c1ff1b850696057888a833b3a8c1a78e9282cf083c0199090827f0d2446388ae827b24f43488922806300c444541078d32428c6838d0b06663412081c2cf0b1e0a5a07bc27b018710ec1a540a9827a0922030cf150a36327a018c03100ae018401890a103da04547b481670185025e01982d0812720dc0db882c80eb069c147406180c200c2033c5f50a95018622280b1225603dc0f6917901ba0c042da803b020d00c6018806709ca06740c78f6701520284030841880cf3db401880130aba3dd4475893112160b8419283bf05e22532018c09300620cdc7b6855d012e122a018c093066e213c27281931f3603d4081848b00623db4100838116ce060c03380730616036c22583ab00ea04fc1468689073104fe36382cb1526197409f407581263e6c08180f5040200c41c0806701b6112c272848b16ce0c2c0398075066e3db451f827f058e129411f8b4e817f0b9c20a4093817e213c85081a50126100c06141678026059a0d2c0bf015e004c049816785661572049c0af201202a400990a10126059c17d830e817f213c8508013017e3db4201855d0566030e6c480c305f502fe42784e50326) (ReplayFast.packedGroup 6 0x16005820f0056000c005820f00420d2c0eb801f003a00c40028649005e00cc0138141111610e40ca805100b500ce0d2800a804f15dc17c82d107c60acc326400580160074219884f000a045400180310066009a01bc00b041e00aa019c911064e097c1e5402f80160ce4445402b815e157a010c01f0b2a26da00fc01d0016001410780ef136e09ec24f804f003e1884819830306160c4c1f1868705660ddc28986530ccd007e24f80f6803b002c002820f003a03bc4db827b093e013c22a80c2803b002c19a8003041e09bc21e82ed161a007401085850116020c0158167003e00bc81086230b2a18f4133806d0599007e001843d006213b4005833505da09bc58681672252048c2878647059a1a7c0a280e90622007c87f402f8016011c0d282308057008404180030016083c61787570a220d2a013c00512d5008600582ed0376000c21e802101fa222a010c005041e02340328100803b002c17681bb00061e4400e808d202a01a438c401d85da16141a4400b800a000c10784750042007412982ed004e00ac01788ff006e002c0198203018e12dc1ac8361189100de10785791cca30bc06d402f85da09bc38c815b08fa16141808d65047e04b437c83de805719243c882ed04de00ac38c802f08fa2d3c18090ef007a405425b81d8804f00840028003003a094c1768475041e009c015802f05fa2d3a017c9f105da09bc2c290f107be08fc32b83010d3d00ae4f888ff005605d4855800d1f8900ae31790ee804f00140018475041e357c01381f903ee00bc0158c49006730bc2b4860e8057000c017820f0056399406d402f800a000c23a8d5f004e077c0fb8021003a094c176815b186a00ae002800308ea357c010801d04a60bb413780310b0a15e484f8c2f0056197432880ed005e0c04095402f80420014001801d04a60bb423a832480570a7c36c81ae804f00840028003003a094c17684751b1100760108005000611d4018867b136e0ad421e82270c562b140a384eb013a0cb469983d1003a357c0138bfd14ca34842f583c70816072c1e44027806201f40fd85850421007610789f11f5209c42dd801d0cc601c2010c005000611d410782e0800b082488c802b0006244410780210c1e15fc0e0800504b20d92002c20f0042183c018834d22661834013802f0066142c03e80050ae223cc468832b05ca21a47cb835311a6072c13682af0dbe1b8c372869b0da21b241028237033500be001820f1062213c2d485a7105a2e0c12c8093059d0016013820f0042183c30691330006045c1229105005e20c442788410b52017c2d3882d1706096400282a6805f00bc88c803308660f9444440338062227c001889d041e0084307857f03820fa4075402f822e0464013824512a1009e019802f0042009c8998853041e183c2bf804b0236083c010860f0afe00bc019804b006e0952025c031114e422417481c101d60fa444f40378042142c899885300fa009c1d590f902c900ce0178003049100be010850b2266214c01383ab041e183c0018031054a23140a3802f123618cc1bd86590cc63562017c20f0042183c00182a5220a00c48998147118a142c429802707560b7c0e58d230cc634a2013d13310a6083c307857f0a16000c0188917004e2b140a3910512aa08ec11c81cb05be427c0328d271a46349482091032232197c331835705e624ea013c003122e422417481c111e20fa449d4021805643ec0019149041e0e0487d837b05ea00840019149006244cc0138147158a180487b865f079e0f44019802f03ba346a019c5b721f60dec17a9133004e222c7cb833d000600c40a3865f158a452430083cf09820b4c46688d30c2e0ac4468402f8006086c4a685c71215009e001802706a6449c17786490606172c16481410ead009e0108027000609f4015c3e51115009e445820f0c2215e41c49133000600c41bd84690cc611c424e90131f0e42c4050870d01b500868b3888a800b000c4188841106e0a144164003800a0cfc0028031009616dc010859d065a000c04e8827108a0d14348916f0ed6222c3528057022a0dba001c021041e000c2cb80ef004e1844178835b041e0e6432e85cd1002042c8a740278042083c001859701de0bc4053859d009617041ad802f03c215fc1cc80330cd209dc311880121c60b8c19d810b2221008610780030b2e03bc002884f05e200aa002c20f0006165c010800505162e0c077864905da012c01b857f155d0016017857f041e000c2cb802701de001402580370b2a25c2025c20f00061832002c20f0006165c0138403029e00c41308327161600141b780bb08f61bba017c20f00061842013c0210006083c308860d06f6445418182aa8043083c00185970042000c1078597004e0bb4029802f138a2c2c018804b06862262025d0fb065a07d2017c027111643ec4e88970804f000c87d84030096222c1fd802f004d012e10780030b2e43ec0188261138a0c9c585836f00961bbc1fd86e710cd012e10780030b2e2c2c19689c5071e1a02017c20f13d606fc83490f7001a06a40ba4027a1f60fec4b885d311ae357c01381fe8007083c00181030043095c077400380060084015c88b01fe029c4d54021800601340e891650062008401789c5064e012c2ca802b109e07d445d404ba2ca00bc19389c504c20084001804d039e)))) (q (q (q (ReplayFast.packedGroup 6 0xeec602402d882237640168db481d3126c19083971b8103861a88c9280bb3cac26d802d18f900de034805d006d01c603881d281b715cc0a6839f02f6189a06cc4cf0b6617c42ef8f2f0706326a06ac52b0a8a176c2a440c7876e17d42f88f311ea60ccc78a40038942000a061c44d000503061e68002817f09a400140bd8306000a05dc37d000502de1e98002816b0f6c00140b38532000a057c40d0005029e1b98002814b073400140898112000a050d11d0005025e197800281271d4c00140918f1e000a02ac0550005023e3168002811b0fd4001408ba0c6000a043c1b5000502168858002810703e400140818ef6000a03dc7af000501d63ec800280e7445c0014071a212000a037d10f000501b6889800280d31384001406589de000a031c4ad0005017e25f800280bb12d4001405b8966000a02cc4e30005015e272800280a7112c0014051888a000a027c4430005013627c8002809713dc001404789ea000a01ec4c7000500de001915b0102022c042803d008e368401b8da4808f000c01e915b0102022c0238dc100960a546e68493065236ca025c003089e033c068804b13da018a025c003195233240488dc100ba36440bb81fd089a377411e80bd0d6a1cbc38e8fab1bb5011e001803d22b6022c03d8047089e012c6c6804d02ee05c422684071f5615942ef89a4809b36344f681a68097022c2048371066607f44f68fb703e235aa023c003052a124c0238dbf066636c2023c357058a36ba01ed04d0006022c27c80031f4a03c47f2403786e20ccc6cf8cd31b4d00be0178854806b15c4079839707823a12017c02f104500ce09782dd07523d12018cf93000500be42780571eda0b5c41483ef106900ae25e8002804300840158c8b07763272015c3c1077a3d0a010cf1318e20c7c78340078006001c18d84d1004200ac10780d104561d8c2d8821d10d100ae001844f0006008426384bd004e000c26883110ec60de4427807d045e27ca013c4c50005009600383170cc6197414d402180060c440108f7515f200948b5844f00063dd47b380f50966009c57c86710512006c245811b153a000c259800706220c5c0398551028e00d434f402780061344188816903462d9c0a44025800619c411a884f10ae110c22c40218006064c7b38041062219c489580a101a2112c2278f97219e06b457c91170036131c25e8289109e0aa47fe811b0766279455883511559007e26f84630221007605f821e8037139c31c88b28007067c00140158ace00167d7806b0b79000e445802102da00144b5888b1222000c8b385b111ca23ac0e389c304ba3b12002c00506ce005400181c700620ad400d889911e20cb4173848e803700c445f800500060ad44458015038e270c052811b135e02c44e48a591cfa009a002c3670006098c00181c708e6000c4e180050d06006a002c0050006071c76089c31d8e178c75684410785005600a88528037000c0e38f811f063b1200ac88b002a3da405a8f75067e000c13181bf06c90056001819f067e0a3a002c01b21f6006c0029105151a0d5400e801f03aa005200fc0030a6605cc2d64015800a158c816800d003a42ac03980150006071c4e183af01aa344a00ec0050ac640b40068a8d220a006c198828b0eca058482580b305b1006e00a801d022a006c00181c71b5900760028563000600748828ad907da048200ec003003e014c15f80ee8037005400285630006071c7e5801b003a0bb432c86630e9e03bc24e82bf04c60dfa00ec01b217e001200dc0050ac63f2c00a8003038e0bec15e8663003a006c61788ff0a5e0dac62880751a863ae40ac885e803b0054331800505f60af42b18fcb0006071c13190f71abe350c75c846d01260564013821718a205bc829401b802a0bec00281cf0cc6197c00e801b016e02cc0c88890803b005400285630006071c2c38537004a057c24c401b802a213c17d80050cc60af42b18fcb0006071c4e18d9d050e344c0008de104d60fdc23f905312ed005600e82f1005600cc060801b0116132402c818101f6005200dc01d05e2006c002802b006641d406090fb00de158c00181c7005e161c0938537004a0db4131845c806700ac7328004801310c400484251d0900ae002801d05e200ac2b1864b0066034c06d90cd0036000c0e389c320ea1144059837b03b61172019c56309922b640c0402b803a0bc4015851f005f001400e82f1039e0d6c87d85630006161c7e8810905d609d4012826306c900ae00e82f10056049c87d8003011603840698131051d00ae00e80030abe0854053845101b10076899801d000a18dc0018a8d04c6222c00181c701a602c4239401d81de00142b18003220a19042af4005803a001401591190f95007600e800500561f2c001802f00660e1402981208067007400181c701de0afc29782b506fd00be002801d0d62222a015c003038e04da013c003138623c41f7893a803b222c001802122ce16c4472800521e2071c00e8e6f03ba38ea010c003003f098c0e38d9c803b000c0e38ec480170f8460b8dc106a236ca004c431084a00b462140058006071c0044003841e000c0058005006e007406e80ab0166213c00f85851cca334c03e8c0d1816304460a81e5058a06c200fc0050a9e083c00280dd003a000c47f8cb902ea031c13384dd1ef10076002820f01b5) (ReplayFast.packedGroup 6 0x115c1f386631b410056002800900b60f5c0458501092d004e28283b5000a03c4009849300120dec331800508ad004e00280f122ce224a008c0110072032c7c08009007a41e400f4011800a004429b8535032e05f433b83ea80233e04002817501e2124c05880171119002e798831f1901002602680058026002c02980050012170c880803700d2018c229901d072a4052004c005002601b4028820f00a600244f6803f06ea0e8403780168013004c036805300220024028820f00a63eac029806d010a00460088013000a0144107820d072202847d3401180da0c8c02e8599002601b4029800980560102002c01300da002c02980d3002a0044002802b00520022002c0130016014402980050b861f7c28780990085004600a806d002214dc29e80168023004c008802b015d005e0308059002d0046005805300a20e84006824b0ab2004c0368043005a052c0a8801101ce0bc406d401180a2014c2ac801300160e84006824b005a0044021815101060512016c06508c2001a00ac00b01a601441078053018632e400a8fb71fc90056107801500a6030c09d4013841e014c01680c30026083c02880531f5600b2014c0290a81004e016805300a2004c1ce806d006a010403380711d8a198c1bd852312cd01c6033806d00e2176c6cb40719b3a019e036806700da37ac2f48dee8083035402080710bd2151a038cf351e320ccc7ab40418bea153201ac02d0016413486080d2805b01b4016803500820054030c07300b23aea020c035005a014c0288013073a01b4020807300e2018464c8f1106a23cb2039c0591eba17a47ad407180a60144009839d006a01b4191820c808300b46c94035802600d403684791bd200b6029805100260e74036820f005a16641c8803500fe00140ce85e500e100d6028820f20fd00b60368053005a01cc1068015006a17ec020407380da014c2f685f1002a0672016c06d00b201b400bc0171ec2179476240178bf61784761401380da083c0098f81005a016400b850500a2014c039807f00f2379203fc5fb0bc23b0c0b18e8f07820d3c62683b51d3901e62f48ebf0cfa269a039c02d1bd201b410780131f0200b402c850500a601cc2f28ec502c600140ce407380da083c0098f81005a016428280531ec2058c00280719e360d3c79b405980b201c42ec85f11d8d01c602c8f5f0bbe3b0202cc5db0bea17b475e402d80a2002c1d3802d096201b2016c505041e014c299853700263e040368051005a0dec044807f22660014331802f00e6129c07a83f30482041a016c53300160e9c29c801300da01442aa8e3b196e3b1410c826b11a9005e10780131f02141c284806d00160144029805900e2058c1cf80170022020401640718212016410780131f02023a02cc5050009004e1078013017e002c02c868b061a0c041af807900a604247ee806d00a216c4038803d0546196c017808f0d323f5c0ae408f80da014c042c479044901e602980c1224101c600b80c701a9005e7e9869901b20b1a009c053041e2b8400980c500a2005c1c380bf00320d8c02c86710a12002c03c807101a62e3c1898305063202a4040c48508bd01e67d2903f049a0c64248401380a64204005824b041e2b841b180130ce2141c284805100e202fc040865b007a0a8c03c80cf010a106c04d8c4a810b1424338800b0496014c8408071041e02fc32d8ae1002600f4151807900b6016426f815f08bd01e6107803d005e016c005805101a6057415c80b280e301c41078ae100a6023c084817680e30164338800b00a2014c1cf800f001a0e1c12584df00a601441cf80110a120ad422f406f81423e0202ec20f00a6030a00ac00b00a60052002c00b00a60012021c06908a6001a00fc251003d00b6032800f001a106c1258006803f1464489400b80a60344038801f00d201940168561001500a62f48028805b007c032807101a2014c208802d07820c846d9401f80a6007c04a850f015e010c02d83b08087007c04a850f0a0e0344038820f00a6161c09d4041810a3cc477e83c1190100a602e84db0666038200fc073015600a403880d1041e014c2b0800b003e00ac1c68486803f02ac029807101a21584005803d00a601c406880ab0ac2002c01484d909ae0334107802f00de198c32e815d00860104072810d003e063430c80e305363f4403c40ab8052136426b807101a2014c023813b091202aa030c5f50be20182055c3b10766144400c806f08bd021607b834f072e31ca021c02b00b6136426b80b3090e0572014c0070052166402380070052083c04280ab00862bdc5668ac70bea20e2042c06f010a001c18383190316061402880b9045a062401e810d01d207143318307062a13fa042c007060e0c640c5818500a202e41168189063a01c429c81bd0a860214089803d01d3014c003807101a20144076813a810b0214213400789be001c023407180a2014c39290d91f6e01147bc8507012a01c4032846101d2137c003c309000d03a60c28307063203e42ad407180a6014403880d101d203440298051219a01c460c8dd90706370a038c07121b103e6116812881ef327c1a88f1481eb01b46cb8051041e014c6f985f508f23eac6f540f39a12341c1948d0481e300ac02640ef9bc637441ac8dc481db11ac427403b8db21e8c01d835d026a088a075cc0317fe)) (q (ReplayFast.packedGroup 5 0x115a014c0050052016c01686d900ae00ea016c029005600b40c78886805b009c01c90168053009c0238029004e011c140400f807e3002006c02d1aa20c7c6a74009801217e42f9800c8013003c0044047800a011a024c0450092063a00dc45b0236006a023c37b004e00ac13f80770021010e02d80270ac100d601a8d4909e6300a01ac03506c20ef46a3404182360a4a01fcc0506b2300a01bc0eb0a060f0418f8d48806b0a5c5ff4033881e0c7c28a40319822019460a80290776158460c402d86c20e5c6aa400b8062002c0168361193d00c67a28f25072e3232016c35900150056002801508cd00a60f48329077a304a011cd9f0652368200fc29d053e0cd48784019800a09fc1d14017a136183a00ac01506520ef4621401598820d84742400f800a17b42fa8ea6801b001475d85ff006500260028ea90bf63cfa003c00d000e00240be800f1fa6463c0228014801f0024007801706c20e0c0158f3c802f003c00380091e420ee401584fc801f001c63d8009190e0d5c27e800d02fa003c022802b231d003e0078009002b4554025400f800e00240be800d18f6321c1ab84fd00563f4a006c009000e003463d8c8706b23262006c00d063e0d84796400d9e7e0e5c7904009800e306c0048dc5072e378a004c009000e130a004c0090a6e40ac015803d0cc60e740bc804f087e116c6f740099bb6306c1c18dc5000f001c0048c1b0782378a004c56100d2011c02d8560800f001c0048fa5001a39ac0f38eba801b36dc007800700322ba42b086bd001a005c8c7400f800e00645748db703a601a400a80a7001e00347d786af0a0a0e747e380a480332f445c98537013d005e05a841d0061001e003800998d6002402d8016800f36dc03e8006802b0e6c7eb4007864215c400380150eaa07ba00ac321063e001c79e8ae900d208a40fd8e30800f0c7c5748015000e005c03190d103f6359a00bc02b07660ec428283d8802b213c02f81b8800f019420e802d000e120c1d983b1003245ca008c011002a0014004805b07ae03c424b84570cc6007c0118961002e0eb2011c0051b1e368c1b48972803f0024002805b07ae004422b86570002198c24b8015012610ac04689db0116007c6e98d8f1b4619f406f4011802a0014078801109250056002800900b60f5c078801504fe0c3c05b832301dd0056004805b000a0f5c24b8015004617fc4b080171b15008e00284570186008a00ac0050012016c1eb8457012610ac04689db002a008a00fc96d000a002402d83d7134a005c008849708ae198c1d64011800a022c004805b07ae03c413f80b70746004404b4017801200141c58329092e) (ReplayFast.packedGroup 4 0x6c02d80270ac2195c32e804706f600f401c90790096004416684cd2046169c55f801d0046368a00dc05b004e00842b0801f008e00f40158035030e055c05d8037021e00c400d802513ce00a2012c3090049006e010802700b6158402381970cba0fac1bd8677000e14cc00f80bb007a00ac08780750cae10b406b84d501922afc02a8413003500de0c3803502ae054c3f58bf506522fca014c01f015a009c02380210176065c32e83eb007a00ac8cd84df0cee108c0034021808e009c01d8175091a00dc014802700b6011c01d803d013a19ec0ba87552242008416684a88077011c013805b056e115a014c51d02ae148460a401f8076009c02d801f0eaa00a45a7401b80360a2201dc043003d00a600f805b056d007e01380050052011c079805b003e00ac4d4401f807a213c015811b00a222f40138047000a00fc00f8015830e065c1b48014803f00ec01e804f0cae1974014837b004e00ac0af8091178600041858481003e00746d04051807a213c08d802900a2015c2964051805622f2027c005007a213c02d802b010e013c05e403f800a00f4427837b00b600fc04380bd023622b201fc37b00b625a401e8029007e0dec015884f023a015c296893e807f00f4427802b007e013e08d88bc807f0dec02d887880770014023802d804e))) (q (q (ReplayFast.packedGroup 3 0xe00a866300110006002801f002a198c0ba80270056000486c80dc8003001400a8093004e007c003866302ea007432d802b085e022c02283a31f020004001401f800a009c02d83d6803b001400a8663004e016c015801d1bae37a41dd831f1b7a07ac611401d800a005433180271bae37a41ac8dca803700f40174015800a0052000c5db0146000200ac01b007a005404e86910042009c023805b0ac2125a00dc015007a0dec421401580b6009c01085610cba007c023837b007a00ac00d80bb00ea154c7ef83f3030e005400e857f0946070c14f84fa803b009c1bd80108037007c023801b012610b200dc01f0042) (ReplayFast.packedGroup 2 0x1ffa003c0010036001400a8663004e00ac004817522a201240258057000a009c00a86630056002c32d805b007a154c006800705de01ec020888e801b003400740098002001400a8663004e00ac1058456800f224c34a88748007001401640018002007c00e8003000a005433180270056115c00c80130021)) (q (ReplayFast.packedGroup 1 0x198c00180078002001400a86630c2200ac0139151000a09fa000c005002a198c013805b00560004003800922a20adc005c40f00661482004c02700b6) (ReplayFast.packedGroup 0 0x2804d0002016c0138007000a00543318003001601ac00b4003802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24649 : (runProg 6 (evenMask 217) (s24649,get4 s24649 0) p24649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h72 h80 h84 h88 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s24649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4633 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1008 20),Z5998,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1859,Z6770,Z1859,Z1859⟩,⟨Z2867,Z7498,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z172 72),(R Z5151 u14 14),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1323,(R (R Z6174 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2209,(R Z6855 u128 128),Z2209,Z2209⟩,⟨(R (R Z3235 u47 47) u61 61),(R Z7641 u88 88),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨Z501,(R Z5542 u38 38),Z501,Z501⟩,⟨(R u93 Z1484 93),Z6362,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2496 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩,⟨⟨(R Z616 u80 80),Z5749,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6532 u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,(R (R Z7419 u16 16) u80 80),Z2666,Z2666⟩,(R Z4122 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4911 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,Z6034,Z1117,Z1117⟩,⟨Z1956,(R (R Z6791 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u124 Z2975 124),Z7528,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z275 72),Z5248,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1358,Z6242,Z1358,Z1358⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,⟨Z3327,(R Z7658 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z531,(R Z5601 u42 42),Z531,Z531⟩,⟨Z1500,Z6416,Z1500,Z1500⟩,⟨Z2522,(R Z7320 u88 88),Z2522,Z2522⟩,⟨Z3765,Z7771,Z3765,Z3765⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5790 u38 38) u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1761,Z6574,Z1761,Z1761⟩,⟨Z2764,(R (R Z7435 u16 16) u80 80),Z2764,Z2764⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4997 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,Z6074,Z1172,Z1172⟩,⟨(R u72 Z2069 72),(R Z6819 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3031 124),(R Z7567 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5288 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1400,Z6280,Z1400,Z1400⟩,⟨(R u124 Z2282 124),Z7064,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3430,(R (R Z7677 u88 88) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z558,(R Z5658 u48 48),Z558,Z558⟩,⟨(R u29 Z1555 29),(R Z6452 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),(R Z7341 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3843,Z7804,Z3843,Z3843⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5827 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,Z6624,Z1821,Z1821⟩,⟨Z2817,(R (R Z7454 u16 16) u80 80),Z2817,Z2817⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5043,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1208 20),Z6126,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2164,(R Z6838 u128 128),Z2164,Z2164⟩,⟨(R u124 Z3094 124),Z7612,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5474 u38 38) u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),(R (R Z6322 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2409 109),(R Z7111 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,(R Z7704 u128 128),Z3575,Z3575⟩⟩,⟨⟨Z581,(R (R (R Z5717 u38 38) u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1593 93),(R Z6488 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3880,(R Z7845 u128 128),Z3880,Z3880⟩⟩,⟨⟨(R u20 Z992 20),Z5964,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1837,Z6676,Z1837,Z1837⟩,⟨Z2845,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2845,Z2845⟩,(R Z4556 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4650 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),Z6006,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,(R (R Z6779 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2887 u128 128),(R Z7506 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z182,(R (R (R Z5160 u14 14) u38 38) u48 48),Z182,Z182⟩,⟨Z1341,(R Z6188 u88 88),Z1341,Z1341⟩,⟨Z2220,Z6860,Z2220,Z2220⟩,⟨(R Z3260 u128 128),(R Z7645 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z505,(R (R Z5552 u38 38) u42 42),Z505,Z505⟩,⟨(R u93 Z1488 93),Z6378,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,(R Z7747 u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5757 u38 38),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2681,Z2681⟩,(R Z4146 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4958 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z6044 u16 16) u80 80),Z1140,Z1140⟩,⟨Z1969,Z6795,Z1969,Z1969⟩,⟨(R u124 Z2987 124),Z7534,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z284 72),Z5254,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1369,Z6250,Z1369,Z1369⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6939 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3352,(R Z7662 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z542,(R Z5610 u42 42),Z542,Z542⟩,⟨(R u29 Z1505 29),Z6426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z7325,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3794,Z7777,Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5796 u38 38) u42 42),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),Z6584,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2776,(R (R Z7439 u16 16) u80 80),Z2776,Z2776⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5013 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z6082,Z1192,Z1192⟩,⟨Z2073,(R Z6823 u88 88),Z2073,Z2073⟩,⟨(R u124 Z3035 124),(R Z7572 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z352 u103 103),Z5309,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R (R Z6298 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u124 Z2288 124),(R (R Z7075 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3465,(R (R Z7686 u88 88) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z562,Z5671,Z562,Z562⟩,⟨(R u29 Z1565 29),(R Z6464 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z7354,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3852,(R Z7811 u128 128),Z3852,Z3852⟩⟩,⟨⟨Z936,(R (R Z5838 u42 42) u48 48),Z936,Z936⟩,⟨Z1825,Z6640,Z1825,Z1825⟩,⟨Z2828,(R (R Z7459 u16 16) u80 80),Z2828,Z2828⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5094 u14 14) u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,Z6134,Z1216,Z1216⟩,⟨Z2176,Z6842,Z2176,Z2176⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7617 u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5482 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R (R Z6330 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z7181,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨Z594,(R (R Z5726 u39 39) u103 103),Z594,Z594⟩,⟨Z1624,Z6496,Z1624,Z1624⟩,⟨(R u113 Z2614 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩,⟨⟨(R u20 Z996 20),(R (R Z5972 u16 16) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1847,Z6696,Z1847,Z1847⟩,⟨Z2849,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2849,Z2849⟩,(R Z4562 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4678,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z6016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,(R (R Z6783 u16 16) u80 80),Z1868,Z1868⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7511 u88 88) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5173 u14 14) u42 42) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z6208,Z1349,Z1349⟩,⟨Z2232,Z6864,Z2232,Z2232⟩,⟨(R u62 Z3268 62),(R Z7649 u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z509,(R (R (R Z5561 u39 39) u48 48) u103 103),Z509,Z509⟩,⟨(R u93 Z1492 93),(R Z6398 u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z5767 u39 39) u103 103),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1736 u42 42),Z6548,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2719 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4974 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),(R Z6054 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1975 u110 110),Z6803,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3011,Z7547,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z288 72),Z5264,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1382,Z6260,Z1382,Z1382⟩,⟨Z2272,(R Z6958 u128 128),Z2272,Z2272⟩,⟨Z3375,(R Z7668 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z546,(R (R Z5620 u38 38) u48 48),Z546,Z546⟩,⟨(R u93 Z1528 93),Z6434,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),(R Z7331 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3813,(R Z7786 u128 128),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5806 u38 38),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),Z6594,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2784 u126 126),(R (R Z7445 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5030 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z6106,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2077 u103 103),(R (R Z6828 u88 88) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u124 Z3080 124),Z7581,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5438 u48 48),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1412,(R (R Z6306 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z7084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3512,Z7690,Z3512,Z3512⟩⟩,⟨⟨Z567,(R (R (R Z5682 u39 39) u48 48) u103 103),Z567,Z567⟩,⟨(R u29 Z1569 29),(R Z6472 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),Z7364,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3857,Z7819,Z3857,Z3857⟩⟩,⟨⟨Z980,(R Z5853 u48 48),Z980,Z980⟩,⟨Z1829,Z6656,Z1829,Z1829⟩,⟨(R Z2837 u103 103),(R (R Z7463 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5123 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z6146,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u110 110),Z6846,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7631 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z488,(R Z5494 u48 48),Z488,Z488⟩,⟨(R u124 Z1449 124),(R (R Z6338 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7195 u16 16) u80 80),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3615,Z7733,Z3615,Z3615⟩⟩,⟨⟨Z605,(R (R Z5733 u42 42) u48 48),Z605,Z605⟩,⟨(R Z1630 u16 16),Z6506,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩,Z4062⟩,⟨⟨(R u20 Z1000 20),(R Z5982 u88 88),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1851,(R (R Z6749 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2853,(R (R Z7484 u16 16) u80 80),Z2853,Z2853⟩,(R (R (R Z4590 u38 38) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4696 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z6024,Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R (R Z6787 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2939 113),Z7522,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5217 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R Z6232 u128 128),Z1354,Z1354⟩,⟨Z2237,Z6869,Z2237,Z2237⟩,⟨Z3318,(R Z7654 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z518,(R Z5577 u48 48),Z518,Z518⟩,⟨(R u93 Z1496 93),Z6408,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z7313,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3730,(R Z7762 u128 128),Z3730,Z3730⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5774 u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1753,Z6564,Z1753,Z1753⟩,⟨Z2734,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2734,Z2734⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4987,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z6062,Z1154,Z1154⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z6811,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨(R u124 Z3026 124),(R Z7556 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z298,(R Z5279 u38 38),Z298,Z298⟩,⟨Z1392,Z6270,Z1392,Z1392⟩,⟨Z2277,Z7039,Z2277,Z2277⟩,⟨Z3413,(R (R Z7672 u88 88) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z554,(R Z5634 u42 42),Z554,Z554⟩,⟨(R u93 Z1534 93),Z6444,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R Z7337 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3821,(R Z7795 u128 128),Z3821,Z3821⟩⟩,⟨⟨Z908,(R (R (R Z5819 u39 39) u42 42) u103 103),Z908,Z908⟩,⟨(R Z1817 u103 103),Z6604,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2796,(R (R Z7449 u16 16) u80 80),Z2796,Z2796⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5036 u42 42),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1202 20),Z6118,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2121 109),Z6832,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),Z7591,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5464 u38 38),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1416,(R (R Z6314 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z7092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3540,(R Z7696 u128 128),Z3540,Z3540⟩⟩,⟨⟨Z574,(R Z5701 u48 48),Z574,Z574⟩,⟨(R u93 Z1583 93),(R Z6480 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),Z7381,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3873,(R Z7829 u128 128),Z3873,Z3873⟩⟩,⟨⟨(R Z986 u84 84),Z5954,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,Z6664,Z1833,Z1833⟩,⟨Z2841,(R (R Z7468 u16 16) u80 80),Z2841,Z2841⟩,(R Z4528 u42 42)⟩⟩,⟨⟨⟨Z139,(R Z5142 u14 14),Z139,Z139⟩,⟨(R u93 Z1299 93),Z6156,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7636 u88 88),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z495,(R Z5527 u48 48),Z495,Z495⟩,⟨(R u124 Z1458 124),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R Z7237 u88 88) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩,⟨Z3633,Z7737,Z3633,Z3633⟩⟩,⟨⟨(R Z612 u80 80),Z5739,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6518,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2659 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R Z4094 u42 42)⟩,⟨⟨(R u20 Z1004 20),Z5990,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1855,(R (R Z6764 u16 16) u80 80),Z1855,Z1855⟩,⟨Z2857,(R Z7489 u88 88),Z2857,Z2857⟩,(R (R (R Z4622 u39 39) u42 42) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4634 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1009 20),Z6000,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1860,Z6771,Z1860,Z1860⟩,⟨Z2869,(R Z7500 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z174 72),(R Z5153 u14 14),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1327,(R (R Z6176 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7642 u88 88) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z502,(R (R Z5543 u39 39) u103 103),Z502,Z502⟩,⟨(R u93 Z1485 93),Z6366,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,Z7743,Z3642,Z3642⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5753 u38 38) u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z7420 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4913 u14 14) u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6036,Z1128,Z1128⟩,⟨Z1960,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1960,Z1960⟩,⟨(R u124 Z2976 124),(R Z7530 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z276 72),(R Z5249 u38 38),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1359,Z6244,Z1359,Z1359⟩,⟨Z2242,Z6887,Z2242,Z2242⟩,⟨Z3328,(R (R Z7659 u88 88) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z536,(R Z5603 u48 48),Z536,Z536⟩,⟨(R u29 Z1501 29),Z6420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z7321,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3767,Z7773,Z3767,Z3767⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,Z6576,Z1762,Z1762⟩,⟨Z2770,(R (R Z7436 u16 16) u80 80),Z2770,Z2770⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5004 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,Z6076,Z1187,Z1187⟩,⟨Z2070,(R Z6820 u88 88),Z2070,Z2070⟩,⟨(R u124 Z3032 124),(R Z7568 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5291 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1403,Z6284,Z1403,Z1403⟩,⟨(R u124 Z2284 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3434,(R Z7678 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z559,Z5659,Z559,Z559⟩,⟨(R u29 Z1556 29),(R Z6456 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R (R Z7342 u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3847,Z7806,Z3847,Z3847⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5828 u39 39) u48 48) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,Z6630,Z1822,Z1822⟩,⟨Z2818,(R (R Z7455 u16 16) u80 80),Z2818,Z2818⟩,(R (R Z4438 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5047 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1210,Z6128,Z1210,Z1210⟩,⟨Z2166,Z6839,Z2166,Z2166⟩,⟨(R u124 Z3098 124),Z7613,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5475 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R (R Z6324 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2411 109),Z7154,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3577,Z7705,Z3577,Z3577⟩⟩,⟨⟨Z585,(R Z5719 u38 38),Z585,Z585⟩,⟨(R u93 Z1594 93),(R (R Z6490 u88 88) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3881⟩,⟨⟨(R u20 Z993 20),Z5966,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1838,Z6680,Z1838,Z1838⟩,⟨Z2846,(R (R Z7474 u16 16) u80 80),Z2846,Z2846⟩,(R (R Z4557 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4652 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z6008,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R Z6780 u16 16) u80 80),Z1864,Z1864⟩,⟨(R Z2889 u88 88),(R Z7507 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1344,Z6192,Z1344,Z1344⟩,⟨Z2223,Z6861,Z2223,Z2223⟩,⟨(R Z3261 u128 128),(R Z7646 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z506,(R (R Z5554 u38 38) u48 48),Z506,Z506⟩,⟨(R u93 Z1489 93),Z6382,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,Z7748,Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5762 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R (R Z4158 u14 14) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4960,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z6046,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u110 110),Z6799,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z2988 124),Z7537,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z285 72),Z5257,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1370,Z6252,Z1370,Z1370⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R Z6941 u16 16) u80 80),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨Z3359,(R Z7663 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z543,Z5611,Z543,Z543⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6428,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),Z7327,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3795,Z7778,Z3795,Z3795⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z6586,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2781 u126 126),(R (R Z7442 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5014 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z6084,Z1193,Z1193⟩,⟨(R u72 Z2074 72),(R Z6824 u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3041,(R Z7575 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5423 u39 39) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1409,(R (R Z6300 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2290,(R (R Z7078 u16 16) u80 80),Z2290,Z2290⟩,⟨Z3495,(R (R Z7687 u88 88) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z563,(R Z5674 u38 38),Z563,Z563⟩,⟨(R u29 Z1566 29),(R Z6466 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),Z7356,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3854,(R Z7814 u128 128),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z941 20),(R Z5839 u42 42),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1826,Z6644,Z1826,Z1826⟩,⟨Z2831,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2831,Z2831⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5095 u14 14) u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1219 20),Z6136,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2177,Z6843,Z2177,Z2177⟩,⟨(R u124 Z3102 124),Z7618,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z455,(R (R (R Z5483 u39 39) u48 48) u103 103),Z455,Z455⟩,⟨Z1442,(R (R Z6332 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2424 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3593,Z7715,Z3593,Z3593⟩⟩,⟨⟨Z599,(R (R (R Z5727 u39 39) u48 48) u103 103),Z599,Z599⟩,⟨(R Z1627 u16 16),Z6498,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2615 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3886⟩,⟨⟨(R u20 Z997 20),Z5974,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1848,(R Z6700 u128 128),Z1848,Z1848⟩,⟨Z2850,(R (R Z7479 u16 16) u80 80),Z2850,Z2850⟩,(R Z4564 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z6018,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,(R (R Z6784 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2895 49),Z7515,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5174 u14 14) u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,Z6210,Z1350,Z1350⟩,⟨Z2233,Z6865,Z2233,Z2233⟩,⟨Z3273,(R (R Z7651 u88 88) u128 128),Z3273,Z3273⟩⟩,⟨⟨Z510,(R (R Z5562 u39 39) u103 103),Z510,Z510⟩,⟨(R u93 Z1493 93),(R Z6402 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3691,Z7757,Z3691,Z3691⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5768 u42 42),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6552,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2720 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R Z6056 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u110 110),(R Z6805 u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,Z7549,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z289 72),Z5267,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1383,Z6264,Z1383,Z1383⟩,⟨(R u124 Z2274 124),(R Z6975 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3378,(R Z7669 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z548,(R Z5621 u38 38),Z548,Z548⟩,⟨(R u93 Z1529 93),Z6436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),(R Z7332 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3814,Z7787,Z3814,Z3814⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5807 u38 38) u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z6596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2785 u126 126),(R (R Z7446 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5031 u39 39) u48 48) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z6108,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6829,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3081 124),Z7582,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5449 u48 48),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1413,(R (R Z6308 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z7085,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3527,Z7691,Z3527,Z3527⟩⟩,⟨⟨Z568,(R (R Z5686 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1580 93),(R Z6474 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z7370,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3861,(R Z7822 u128 128),Z3861,Z3861⟩⟩,⟨⟨(R Z983 u84 84),(R Z5856 u48 48),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1830,Z6658,Z1830,Z1830⟩,⟨(R Z2838 u103 103),(R (R Z7464 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5133 u14 14) u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z6148,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u110 110),(R Z6847 u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7633 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z489,(R Z5502 u48 48),Z489,Z489⟩,⟨Z1451,(R (R Z6342 u16 16) u80 80),Z1451,Z1451⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7197 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3617,Z7734,Z3617,Z3617⟩⟩,⟨⟨Z606,(R Z5734 u42 42),Z606,Z606⟩,⟨(R (R Z1653 u80 80) u88 88),Z6508,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u20 Z2644 20),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z4070⟩,⟨⟨(R u20 Z1001 20),(R Z5984 u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1852,Z6754,Z1852,Z1852⟩,⟨Z2854,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2854,Z2854⟩,(R (R (R Z4592 u38 38) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4706 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z6026 u128 128),Z1108,Z1108⟩,⟨(R Z1920 u103 103),(R (R Z6788 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2942,Z7524,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5227 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R (R Z6234 u16 16) u80 80),Z1355,Z1355⟩,⟨Z2238,Z6870,Z2238,Z2238⟩,⟨Z3323,(R Z7655 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z519,(R Z5580 u48 48),Z519,Z519⟩,⟨(R u93 Z1497 93),Z6410,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z7315,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3732,(R Z7765 u128 128),Z3732,Z3732⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5775,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1755,(R Z6568 u128 128),Z1755,Z1755⟩,⟨(R u62 Z2749 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4991,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6066,Z1155,Z1155⟩,⟨(R (R (R Z2056 u8 8) u38 38) u48 48),Z6812,(R (R (R Z2056 u8 8) u38 38) u48 48),(R (R (R Z2056 u8 8) u38 38) u48 48)⟩,⟨(R u124 Z3028 124),(R Z7560 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z300,(R (R Z5280 u38 38) u48 48),Z300,Z300⟩,⟨Z1394,Z6272,Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z7054,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3417,(R Z7673 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z555,(R Z5638 u48 48),Z555,Z555⟩,⟨(R Z1552 u126 126),(R Z6446 u128 128),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2553 113),(R Z7338 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3823,Z7797,Z3823,Z3823⟩⟩,⟨⟨Z926,(R (R (R Z5822 u39 39) u42 42) u103 103),Z926,Z926⟩,⟨Z1818,Z6608,Z1818,Z1818⟩,⟨Z2809,(R (R Z7451 u16 16) u80 80),Z2809,Z2809⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5037 u42 42) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z6120,Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3088 124),Z7592,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5465 u39 39) u103 103),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u20 Z1418 20),(R (R Z6316 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2325 109),(R Z7094 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩,⟨⟨Z575,(R (R Z5709 u39 39) u103 103),Z575,Z575⟩,⟨(R u93 Z1590 93),(R Z6482 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z7382 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3874,Z7833,Z3874,Z3874⟩⟩,⟨⟨Z988,Z5958,Z988,Z988⟩,⟨Z1834,Z6666,Z1834,Z1834⟩,⟨Z2842,(R (R Z7469 u16 16) u80 80),Z2842,Z2842⟩,(R Z4534 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z5143 u14 14) u48 48),Z141,Z141⟩,⟨Z1307,Z6160,Z1307,Z1307⟩,⟨Z2197,Z6851,Z2197,Z2197⟩,⟨Z3211,(R Z7637 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z496,Z5528,Z496,Z496⟩,⟨(R Z1460 u84 84),Z6350,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2490 49),Z7240,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩,⟨⟨(R Z613 u80 80),Z5742,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6520,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2660,(R (R Z7415 u16 16) u80 80),Z2660,Z2660⟩,(R Z4096 u42 42)⟩,⟨⟨(R u20 Z1005 20),Z5992,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1856,Z6766,Z1856,Z1856⟩,⟨Z2858,Z7490,Z2858,Z2858⟩,(R (R Z4626 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4646 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1014 20),Z6002,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1861,Z6773,Z1861,Z1861⟩,⟨Z2872,(R Z7501 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R (R Z5157 u14 14) u38 38) u39 39) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1329,Z6182,Z1329,Z1329⟩,⟨Z2218,Z6857,Z2218,Z2218⟩,⟨(R Z3258 u128 128),(R Z7643 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z503,Z5547,Z503,Z503⟩,⟨(R u93 Z1486 93),Z6368,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,Z7745,Z3644,Z3644⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5754 u38 38) u42 42),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2671 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z6038,Z1138,Z1138⟩,⟨Z1962,Z6793,Z1962,Z1962⟩,⟨Z2982,Z7532,Z2982,Z2982⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5250 u39 39) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1360,(R Z6246 u88 88),Z1360,Z1360⟩,⟨Z2251,(R (R Z6932 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3339,(R Z7660 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z539,Z5604,Z539,Z539⟩,⟨(R u29 Z1502 29),Z6422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z7323,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3774,(R Z7775 u128 128),Z3774,Z3774⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5792 u38 38) u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1763,Z6578,Z1763,Z1763⟩,⟨Z2772,(R (R Z7437 u16 16) u80 80),Z2772,Z2772⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5007 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z6078,Z1190,Z1190⟩,⟨(R u72 Z2071 72),(R Z6821 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3033 124),(R Z7569 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5298 u48 48),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1406,Z6286,Z1406,Z1406⟩,⟨(R u124 Z2285 124),(R (R Z7069 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3460,(R (R Z7681 u88 88) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z560,(R (R Z5664 u39 39) u103 103),Z560,Z560⟩,⟨(R u29 Z1557 29),(R Z6458 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z7345,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3848,(R Z7807 u128 128),Z3848,Z3848⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5831 u39 39) u48 48) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,Z6632,Z1823,Z1823⟩,⟨Z2820,(R (R Z7456 u16 16) u80 80),Z2820,Z2820⟩,(R Z4442 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5050 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1212 20),Z6130,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2170,Z6840,Z2170,Z2170⟩,⟨(R (R u124 Z3099 124) u128 128),Z7614,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5476 u38 38) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1427 20),(R (R Z6326 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2412 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3578,Z7706,Z3578,Z3578⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5720 u38 38) u48 48),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z6492 u88 88) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3883⟩,⟨⟨(R u20 Z994 20),Z5968,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1845,(R Z6688 u128 128),Z1845,Z1845⟩,⟨Z2847,(R (R Z7475 u16 16) u80 80),Z2847,Z2847⟩,(R (R Z4558 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4654 u42 42) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z6012,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1865,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1865,Z1865⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7509 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z5168 u14 14) u39 39) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1347,Z6198,Z1347,Z1347⟩,⟨Z2224,(R Z6862 u128 128),Z2224,Z2224⟩,⟨Z3263,(R Z7647 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z507,(R (R (R Z5559 u39 39) u42 42) u103 103),Z507,Z507⟩,⟨(R u93 Z1490 93),Z6386,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,Z7749,Z3651,Z3651⟩⟩,⟨⟨Z714,(R (R (R Z5763 u39 39) u48 48) u103 103),Z714,Z714⟩,⟨(R (R Z1733 u38 38) u42 42),Z6544,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2708 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R (R Z4160 u14 14) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4961 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),Z6050,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u110 110),Z6800,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2997 u126 126),(R Z7538 u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5260 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1380,Z6256,Z1380,Z1380⟩,⟨Z2269,(R (R Z6944 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3372,(R (R Z7666 u88 88) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z544,Z5613,Z544,Z544⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6430,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),Z7328,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3799,Z7782,Z3799,Z3799⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5798 u38 38) u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z6588,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2782 u126 126),(R (R (R Z7443 u16 16) u80 80) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,Z5017,Z87,Z87⟩,⟨(R Z1195 u88 88),Z6088,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u72 Z2075 72),(R Z6825 u88 88),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z3044,(R Z7576 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z383 72),(R Z5426 u48 48),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1410,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩,⟨⟨Z564,(R (R Z5675 u38 38) u48 48),Z564,Z564⟩,⟨(R u29 Z1567 29),(R Z6468 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z7357,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3855,(R Z7816 u128 128),Z3855,Z3855⟩⟩,⟨⟨Z962,(R (R Z5843 u42 42) u48 48),Z962,Z962⟩,⟨Z1827,Z6648,Z1827,Z1827⟩,⟨(R Z2834 u103 103),(R (R Z7461 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5097 u14 14) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z6140,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6844,Z2182,Z2182⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7622 u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z5484 u39 39) u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u124 Z1443 124),(R (R Z6334 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2433 u103 103),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3613,(R Z7717 u128 128),Z3613,Z3613⟩⟩,⟨⟨Z600,(R (R Z5728 u39 39) u103 103),Z600,Z600⟩,⟨Z1628,Z6500,Z1628,Z1628⟩,⟨(R u113 Z2616 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3958⟩,⟨⟨(R u20 Z998 20),Z5978,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1849,(R Z6708 u128 128),Z1849,Z1849⟩,⟨Z2851,(R (R Z7481 u16 16) u80 80),Z2851,Z2851⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1091,Z6020,Z1091,Z1091⟩,⟨Z1870,(R (R Z6785 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5178 u14 14) u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z6212,Z1352,Z1352⟩,⟨Z2235,Z6866,Z2235,Z2235⟩,⟨(R u62 Z3279 62),(R Z7652 u88 88),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z511,(R Z5566 u42 42),Z511,Z511⟩,⟨(R u93 Z1494 93),(R Z6404 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R Z7308 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3726,(R Z7758 u128 128),Z3726,Z3726⟩⟩,⟨⟨(R Z722 u110 110),(R Z5770 u42 42),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1749,Z6556,Z1749,Z1749⟩,⟨(R u113 Z2726 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4983 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z6058,Z1148,Z1148⟩,⟨Z2030,(R Z6806 u88 88),Z2030,Z2030⟩,⟨(R Z3020 u60 60),Z7550,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z291,(R (R Z5269 u39 39) u103 103),Z291,Z291⟩,⟨Z1388,Z6266,Z1388,Z1388⟩,⟨Z2275,Z7017,Z2275,Z2275⟩,⟨Z3384,(R Z7670 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R Z5626 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1531 93),Z6440,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z7334 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3816,(R Z7790 u128 128),Z3816,Z3816⟩⟩,⟨⟨Z883,(R (R Z5810 u38 38) u48 48),Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z6600 u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2786 u126 126),(R (R Z7447 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5032 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R Z6112 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6830,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3082 124),(R Z7587 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5455 u38 38),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1414,(R (R Z6310 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z7086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3528,Z7692,Z3528,Z3528⟩⟩,⟨⟨Z569,(R Z5693 u48 48),Z569,Z569⟩,⟨(R u93 Z1581 93),(R Z6476 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),Z7371,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3866,Z7823,Z3866,Z3866⟩⟩,⟨⟨(R Z984 u84 84),Z5859,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1831,Z6660,Z1831,Z1831⟩,⟨(R Z2839 u103 103),(R (R Z7466 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5140 u14 14) u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z6152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u110 110),Z6848,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7634 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z491,(R (R Z5524 u39 39) u103 103),Z491,Z491⟩,⟨(R u124 Z1452 124),(R (R Z6344 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z7200 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩,⟨⟨Z607,(R Z5737 u42 42),Z607,Z607⟩,⟨(R (R Z1654 u88 88) u128 128),Z6510,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u20 Z2647 20),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4074⟩,⟨⟨(R u20 Z1002 20),Z5986,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1853,Z6755,Z1853,Z1853⟩,⟨Z2855,(R (R Z7486 u16 16) u80 80),Z2855,Z2855⟩,(R (R Z4594 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z6028 u128 128),Z1111,Z1111⟩,⟨Z1951,(R (R Z6789 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2946,Z7525,Z2946,Z2946⟩⟩,⟨⟨Z244,(R Z5230 u48 48),Z244,Z244⟩,⟨Z1356,(R (R Z6236 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2239,Z6872,Z2239,Z2239⟩,⟨Z3324,(R Z7656 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z522,Z5587,Z522,Z522⟩,⟨(R u93 Z1498 93),Z6412,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z7318,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,Z7769,Z3756,Z3756⟩⟩,⟨⟨Z767,(R Z5779 u48 48),Z767,Z767⟩,⟨Z1759,Z6570,Z1759,Z1759⟩,⟨(R Z2757 u38 38),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z4226 u42 42)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,Z6068,Z1158,Z1158⟩,⟨Z2067,Z6813,Z2067,Z2067⟩,⟨(R u124 Z3029 124),(R Z7563 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z5285 u39 39) u42 42) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1395,Z6276,Z1395,Z1395⟩,⟨(R u124 Z2280 124),Z7055,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3420,(R Z7674 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z556,(R Z5646 u48 48),Z556,Z556⟩,⟨Z1553,(R Z6448 u128 128),Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R Z7339 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3824,Z7798,Z3824,Z3824⟩⟩,⟨⟨Z927,(R (R (R Z5823 u39 39) u48 48) u103 103),Z927,Z927⟩,⟨Z1819,Z6616,Z1819,Z1819⟩,⟨(R Z2810 u39 39),(R (R (R Z7452 u16 16) u80 80) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5038 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R Z6122 u88 88),Z1205,Z1205⟩,⟨(R u109 Z2128 109),Z6834,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3092 124),(R Z7604 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5467,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1419,(R (R Z6318 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z7100,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3572,Z7700,Z3572,Z3572⟩⟩,⟨⟨Z579,Z5713,Z579,Z579⟩,⟨(R u93 Z1591 93),(R Z6484 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3875,(R Z7836 u128 128),Z3875,Z3875⟩⟩,⟨⟨(R u20 Z990 20),Z5960,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1835,Z6668,Z1835,Z1835⟩,⟨Z2843,(R (R Z7470 u16 16) u80 80),Z2843,Z2843⟩,Z4538⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5149 u14 14) u39 39) u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1316,Z6162,Z1316,Z1316⟩,⟨Z2198,Z6852,Z2198,Z2198⟩,⟨Z3216,(R Z7638 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z497,(R Z5537 u48 48),Z497,Z497⟩,⟨(R u29 Z1477 29),(R Z6354 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z7265,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3637,(R Z7740 u128 128),Z3637,Z3637⟩⟩,⟨⟨(R Z614 u80 80),(R Z5743 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6526,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2662 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4102 u48 48)⟩,⟨⟨(R u20 Z1006 20),Z5994,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1857,(R Z6767 u88 88),Z1857,Z1857⟩,⟨Z2859,Z7494,Z2859,Z2859⟩,(R (R (R Z4630 u39 39) u48 48) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4648 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z6004,Z1042,Z1042⟩,⟨Z1862,Z6774,Z1862,Z1862⟩,⟨Z2878,(R Z7505 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5158 u14 14) u38 38) u42 42),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1335,(R Z6186 u88 88),Z1335,Z1335⟩,⟨Z2219,Z6858,Z2219,Z2219⟩,⟨(R Z3259 u128 128),(R Z7644 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z504,Z5550,Z504,Z504⟩,⟨(R u93 Z1487 93),Z6374,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,Z7746,Z3645,Z3645⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5755 u38 38),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2677 u84 84),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4932 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R (R Z6042 u16 16) u80 80),Z1139,Z1139⟩,⟨Z1963,(R Z6794 u88 88),Z1963,Z1963⟩,⟨(R u124 Z2986 124),Z7533,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z282,(R Z5253 u48 48),Z282,Z282⟩,⟨Z1368,(R Z6248 u88 88),Z1368,Z1368⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨Z3351,(R Z7661 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z541,(R (R Z5609 u39 39) u103 103),Z541,Z541⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6424,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),Z7324,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3793,Z7776,Z3793,Z3793⟩⟩,⟨⟨Z776,(R (R (R Z5795 u38 38) u39 39) u103 103),Z776,Z776⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨Z2773,(R (R Z7438 u16 16) u80 80),Z2773,Z2773⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5008,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z6080,Z1191,Z1191⟩,⟨(R u72 Z2072 72),(R Z6822 u88 88),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u124 Z3034 124),(R Z7571 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z334 72),(R Z5306 u48 48),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1407,(R (R Z6294 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u124 Z2287 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3463,(R (R Z7684 u88 88) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z561,Z5666,Z561,Z561⟩,⟨(R u29 Z1564 29),(R Z6460 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7353,Z2575,Z2575⟩,⟨Z3849,Z7808,Z3849,Z3849⟩⟩,⟨⟨Z934,(R (R Z5834 u39 39) u103 103),Z934,Z934⟩,⟨Z1824,Z6636,Z1824,Z1824⟩,⟨Z2822,(R (R Z7457 u16 16) u80 80),Z2822,Z2822⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5068 u14 14) u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1214 20),Z6132,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2171,Z6841,Z2171,Z2171⟩,⟨(R (R u124 Z3100 124) u128 128),Z7615,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5477 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1430 20),(R (R Z6328 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2420 109),Z7180,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3589,(R Z7711 u128 128),Z3589,Z3589⟩⟩,⟨⟨Z593,(R (R (R Z5725 u39 39) u42 42) u103 103),Z593,Z593⟩,⟨Z1606,Z6494,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3884⟩,⟨⟨(R u20 Z995 20),(R (R Z5970 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1846,Z6692,Z1846,Z1846⟩,⟨Z2848,(R (R Z7477 u16 16) u80 80),Z2848,Z2848⟩,(R (R Z4560 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4656 u42 42) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z6014,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R (R Z6782 u16 16) u80 80),Z1867,Z1867⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7510 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z194,(R (R Z5172 u14 14) u42 42),Z194,Z194⟩,⟨Z1348,Z6200,Z1348,Z1348⟩,⟨Z2229,Z6863,Z2229,Z2229⟩,⟨(R u62 Z3266 62),(R Z7648 u88 88),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z508,(R (R Z5560 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 Z1491 93),Z6394,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3689,Z7750,Z3689,Z3689⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5764 u39 39) u103 103),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1735 u38 38),Z6546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2714 113),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4162 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1144 u88 88),Z6052,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u110 110),Z6801,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2999,Z7546,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z287 72),(R Z5263 u48 48),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1381,Z6258,Z1381,Z1381⟩,⟨(R u124 Z2271 124),Z6952,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3373,(R Z7667 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z545,(R Z5619 u38 38),Z545,Z545⟩,⟨(R u93 Z1527 93),Z6432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z7329,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3811,Z7783,Z3811,Z3811⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5802 u38 38) u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,⟨Z2783,(R (R Z7444 u16 16) u80 80),Z2783,Z2783⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5021 u38 38) u39 39) u103 103),Z88,Z88⟩,⟨(R Z1196 u88 88),Z6090,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2076 72),(R Z6826 u88 88),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3051,(R (R Z7577 u88 88) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z386 72),(R Z5436 u42 42),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1411,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z7082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7689,Z3506,Z3506⟩⟩,⟨⟨Z565,(R (R Z5681 u39 39) u103 103),Z565,Z565⟩,⟨(R u29 Z1568 29),(R Z6470 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),Z7362,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3856,Z7818,Z3856,Z3856⟩⟩,⟨⟨Z979,(R Z5849 u42 42),Z979,Z979⟩,⟨Z1828,(R Z6652 u128 128),Z1828,Z1828⟩,⟨(R Z2836 u103 103),(R (R Z7462 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4486 u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5122 u14 14) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z6142,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u110 110),Z6845,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7626 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z486,(R (R Z5489 u42 42) u48 48),Z486,Z486⟩,⟨(R u124 Z1446 124),(R (R Z6336 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2466,(R (R Z7191 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3614,(R Z7726 u128 128),Z3614,Z3614⟩⟩,⟨⟨Z601,(R (R Z5731 u39 39) u103 103),Z601,Z601⟩,⟨(R Z1629 u16 16),Z6504,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2617 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4050 u14 14)⟩,⟨⟨(R u20 Z999 20),Z5980,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1850,(R Z6712 u128 128),Z1850,Z1850⟩,⟨Z2852,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2852,Z2852⟩,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4694 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z6022,Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R Z6786 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),(R Z7521 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5186 u14 14) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z6216,Z1353,Z1353⟩,⟨Z2236,(R Z6868 u128 128),Z2236,Z2236⟩,⟨Z3317,(R Z7653 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z5572 u48 48),Z512,Z512⟩,⟨(R u93 Z1495 93),Z6406,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z7311,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3729,Z7759,Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5773 u42 42),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1751,Z6560,Z1751,Z1751⟩,⟨Z2731,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2731,Z2731⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4986 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z6060,Z1151,Z1151⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6807,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R Z3023 u60 60),(R Z7551 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z293,Z5271,Z293,Z293⟩,⟨Z1391,Z6268,Z1391,Z1391⟩,⟨(R u124 Z2276 124),(R Z7030 u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3385,(R Z7671 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z5627 u39 39) u48 48) u103 103),Z551,Z551⟩,⟨(R u93 Z1532 93),Z6442,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R Z7336 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3818,(R Z7793 u128 128),Z3818,Z3818⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1815,Z6602,Z1815,Z1815⟩,⟨Z2787,(R (R Z7448 u16 16) u80 80),Z2787,Z2787⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5035 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z6114,Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z6831,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3086 124),Z7590,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5459 u48 48),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u20 Z1415 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),Z7089,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,Z7694,Z3536,Z3536⟩⟩,⟨⟨Z573,Z5697,Z573,Z573⟩,⟨(R u93 Z1582 93),(R Z6478 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),Z7380,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3868,(R Z7826 u128 128),Z3868,Z3868⟩⟩,⟨⟨(R Z985 u84 84),(R Z5865 u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1832,Z6662,Z1832,Z1832⟩,⟨Z2840,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2840,Z2840⟩,(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5141 u14 14) u42 42),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z6154,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u110 110),Z6849,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3169 62),(R Z7635 u88 88),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z492,Z5526,Z492,Z492⟩,⟨(R u124 Z1455 124),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z7231 u88 88),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3632,Z7736,Z3632,Z3632⟩⟩,⟨⟨Z611,(R Z5738 u48 48),Z611,Z611⟩,⟨(R (R Z1655 u80 80) u128 128),Z6512,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2649 u60 60),(R (R Z7412 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4078⟩,⟨⟨(R u20 Z1003 20),Z5988,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1854,Z6756,Z1854,Z1854⟩,⟨Z2856,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2856,Z2856⟩,(R (R Z4596 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4720,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6032,Z1114,Z1114⟩,⟨Z1954,(R (R Z6790 u16 16) u80 80),Z1954,Z1954⟩,⟨(R (R Z2970 u42 42) u60 60),Z7526,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5242 u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1357,Z6238,Z1357,Z1357⟩,⟨Z2240,(R Z6873 u128 128),Z2240,Z2240⟩,⟨Z3326,(R Z7657 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z525,(R Z5593 u48 48),Z525,Z525⟩,⟨(R u93 Z1499 93),Z6414,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),(R Z7319 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3763,Z7770,Z3763,Z3763⟩⟩,⟨⟨(R Z771 u80 80),Z5785,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1760,Z6572,Z1760,Z1760⟩,⟨Z2763,(R (R Z7434 u16 16) u80 80),Z2763,Z2763⟩,(R Z4234 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4994 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z6070,Z1167,Z1167⟩,⟨Z2068,(R Z6818 u88 88),Z2068,Z2068⟩,⟨(R u124 Z3030 124),(R Z7565 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5287 u39 39) u48 48) u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1396,Z6278,Z1396,Z1396⟩,⟨Z2281,(R Z7056 u88 88),Z2281,Z2281⟩,⟨Z3422,(R Z7676 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z557,(R Z5656 u42 42),Z557,Z557⟩,⟨(R u29 Z1554 29),(R Z6450 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R Z7340 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3830,Z7803,Z3830,Z3830⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5824 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1820,Z6620,Z1820,Z1820⟩,⟨Z2815,(R (R Z7453 u16 16) u80 80),Z2815,Z2815⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5042 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1206 20),(R Z6124 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2133,Z6836,Z2133,Z2133⟩,⟨(R u124 Z3093 124),Z7605,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z406,(R (R (R Z5473 u38 38) u39 39) u103 103),Z406,Z406⟩,⟨(R u20 Z1421 20),(R (R Z6320 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7109 u88 88),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩,⟨⟨Z580,Z5716,Z580,Z580⟩,⟨(R u93 Z1592 93),(R Z6486 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3879,(R Z7839 u128 128),Z3879,Z3879⟩⟩,⟨⟨(R u20 Z991 20),Z5962,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1836,(R Z6672 u128 128),Z1836,Z1836⟩,⟨Z2844,(R (R Z7472 u16 16) u80 80),Z2844,Z2844⟩,Z4550⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5150 u14 14) u42 42),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1322,Z6164,Z1322,Z1322⟩,⟨Z2199,Z6853,Z2199,Z2199⟩,⟨(R (R Z3234 u47 47) u61 61),(R Z7640 u88 88),(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨Z498,Z5538,Z498,Z498⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6358,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2492 49),(R Z7277 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3639,Z7741,Z3639,Z3639⟩⟩,⟨⟨Z615,(R Z5746 u48 48),Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2665 124),(R (R Z7418 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z4106⟩,⟨⟨(R u20 Z1007 20),Z5996,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1858,Z6769,Z1858,Z1858⟩,⟨Z2860,Z7495,Z2860,Z2860⟩,(R (R (R Z4632 u39 39) u48 48) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24649 ok24649)
