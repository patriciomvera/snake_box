import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s40066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1908921) (lf 114360350015526) (lf 57349)) (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 139652204838996) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104422856248672326) (lf 1071957876786708536) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 6789194543922755797030) (lf 79790579942186610048679940)) (node (lf 126456052375686) (lf 7822176177757792567324) (lf 126456052375686) (lf 126456052375686)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 7231790284410349322248) (lf 15101305037) (lf 15101305037))) (node (node (lf 2080514063) (lf 3293509) (lf 2080514063) (lf 2080514063)) (node (lf 97318390292645) (lf 94569274638376) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 1130512368053829652) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 78074720927756) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 7822284277342989189172) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 16846340214) (lf 7449698375) (lf 7449698375)) (node (lf 130307430383788) (lf 7305658332095684329492) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 127555697705016) (lf 1409359877)) (node (lf 846763051944411276) (lf 85772107743256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526441) (lf 138005084799003) (lf 12953526441) (lf 12953526441)) (node (lf 1761493) (lf 1107993270875504708) (lf 1761493) (lf 1761493))) (node (node (lf 110511187435657) (lf 3522847) (lf 7305793455477668479024) (lf 110511187435657)) (node (lf 57728185999397) (lf 7896071240443822080028) (lf 57728185999397) (lf 57728185999397)) (node (lf 96718788228421268288241712) (lf 1098963530625744908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523603999) (lf 114358336749576) (lf 8523603999) (lf 8523603999))) (node (node (lf 44531361898509) (lf 3391829) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 7822320299542938452008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 792718756635082774) (lf 15638012101) (lf 15638012101)) (node (lf 6912794663) (lf 7674638245168773726220) (lf 6912794663) (lf 6912794663))) (node (node (lf 17044108140563) (lf 7084234350616960499728) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 7896071254737473241142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 1130537657895387172) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 9002947938064399990804) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 135253218738246) (lf 11074183301)) (node (lf 999903581552459918) (lf 7527046284777389129752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 1130494775062216712) (lf 1548443) (lf 1548443)) (node (lf 1646745) (lf 1130533262801600592) (lf 1646745) (lf 1646745))) (node (node (lf 1155085) (lf 3408175) (lf 9445624779629170049080) (lf 1155085)) (node (lf 101716705222821) (lf 7379454321087469649950) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940561512800755716) (lf 1130500273023090702) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101305041) (lf 7305658325498614562824) (lf 15101305041) (lf 15101305041))) (node (node (lf 114908697059465) (lf 3440993) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477613) (lf 139649252048936) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 96766553096206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834823) (lf 6346391609265000529936) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 139650191573046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7718215763) (lf 1130534359494672422) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086116386258998) (lf 7305658333195195957270) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13355786375) (lf 3457291) (lf 140753461313646) (lf 13355786375)) (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 1098963530357309448) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3391803) (lf 9076734940747651481668) (lf 95117487743109)) (node (lf 368683) (lf 7527172388865490616350) (lf 368683) (lf 368683)) (node (lf 127008023044231) (lf 1107970730014720014) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 7674728314962298044424) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 109962706092076) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7231799298206673846292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759285257) (lf 7379472327789397770256) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 1130533260654116912) (lf 16443416787) (lf 16443416787)) (node (lf 9372058511608756486326) (lf 9445795897723312766998) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 155655) (lf 1007731) (lf 101166881374256) (lf 155655)) (node (lf 221195) (lf 109960827043856) (lf 221195) (lf 221195)) (node (lf 106115288719513) (lf 1835104) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577650899) (lf 1153059505665212472) (lf 16577650899) (lf 16577650899))) (node (node (lf 79791760605869320014209030) (lf 3490073) (lf 7231952430489609371686) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 7527046286976412385308) (lf 22542605918217) (lf 22542605918217)) (node (lf 516127) (lf 1130504670935449612) (lf 516127) (lf 516127)) (node (lf 14832738461) (lf 82472499068936) (lf 14832738461) (lf 14832738461))) (node (node (lf 253967) (lf 3293511) (lf 253967) (lf 253967)) (node (lf 103915728511141) (lf 7527082322370501181480) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 1130531059751780372) (lf 13490512069) (lf 13490512069)) (node (lf 15906676901) (lf 90169349013516) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 7527172400960118521908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449665551) (lf 792723704772952100) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663206) (lf 7674674278363839266836) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 108864805060676) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 86871619387416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 1130480481410842632) (lf 516157) (lf 516157)) (node (lf 15101255833) (lf 1130517868967493702) (lf 15101255833) (lf 15101255833))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 8560181059691454447664) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 7822320292945868685340) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806492703664571351088) (lf 1153059502712422412) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 17114587351) (lf 134149546344456) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175837705) (lf 3424599) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449485351) (lf 9371846801737359360040) (lf 7449485351) (lf 7449485351)) (node (lf 14027399305) (lf 882790749182656534) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 5534689832924518449166) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 7527172402059630149686) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 828753601303609382) (lf 123709085556937) (lf 123709085556937)) (node (lf 1675403390463279156) (lf 90170020102166) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 130855843250256) (lf 1006706695)) (node (lf 10773132750418941878276) (lf 9371720692151699734552) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564827) (lf 1130504670667014152) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1130537660848177232) (lf 761931) (lf 761931))) (node (node (lf 42334217707533) (lf 3244337) (lf 9445669815625443835960) (lf 42334217707533)) (node (lf 128105521160357) (lf 94568603549726) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 1130511268139532302) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 6789194527430081380360) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114910844559501) (lf 3539297) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477585) (lf 98967589650476) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 11007123492) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 114358739402766) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532423) (lf 7379409277394614468624) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 7896125303430559924288) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 7674638250666331865110) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 6494001601647080685604) (lf 11208417415)) (node (lf 1026919682362613892) (lf 112160387203096) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11658630518499183001628) (lf 1153059502443986952) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1728667) (lf 1130537662861443182) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 3277117) (lf 8781587036667273412678) (lf 112711552868493)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 10403086356) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315726437) (lf 7674737322161552801800) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (node (lf 7717953587) (lf 7896161321232462676012) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 16846028880) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639370194860933196) (lf 91269397528596) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1261038683667202056) (lf 9371720687753653223440) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 31339772813337) (lf 139651399532616) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803989) (lf 1107982275759226928) (lf 14832803989) (lf 14832803989)) (node (lf 17249001657) (lf 107763145932836) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 127555160834096) (lf 1138821)) (node (lf 1269899) (lf 116557896908816) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 85221681618958) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 1130517868833275972) (lf 16577650887) (lf 16577650887))) (node (node (lf 110510650499207) (lf 3473693) (lf 9445561719338782097446) (lf 110510650499207)) (node (lf 57727649128487) (lf 7379508363183486566428) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575583) (lf 1130512367516958732) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 7674521149379438624776) (lf 794719) (lf 794719))) (node (node (lf 711647915559436422) (lf 3391821) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812916909) (lf 7896026211044618059816) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035271) (lf 1130537656821645332) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (node (lf 139654017663206) (lf 8560172037099036901396) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 4630814725) (lf 17249067201) (lf 130855037943876) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 7084306412609045069848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516147) (lf 1130484879457419272) (lf 516147) (lf 516147)) (node (lf 1843413) (lf 1071965573368102982) (lf 1843413) (lf 1843413))) (node (node (lf 1138699) (lf 3211559) (lf 9076734929752535203888) (lf 1138699)) (node (lf 92919941079177) (lf 116558702215196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151792) (lf 675618017685717006) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12987084341976450695248) (lf 6493992579054663139336) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10035244958226898321416) (lf 3391835) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449403407) (lf 112161460944936) (lf 7449403407) (lf 7449403407)) (node (lf 1663051) (lf 936833944711200790) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 6124994650483552600078) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546408279848181778) (lf 6641530507245635469328) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 891803996086911014) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 107762206408726) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 129757942218856) (lf 1543626759)) (node (lf 10773348927599370608644) (lf 7896017195049270280216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 2056371) (lf 1130512367248523272) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 128104984289417) (lf 98966650126366) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276964864197) (lf 1130517865209397262) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 876647) (lf 8560081958509419560968) (lf 876647) (lf 876647))) (node (node (lf 7674638247921714299016) (lf 3211625) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11215908654132547092496) (lf 100067101294636) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344237589254090412032012) (lf 11811553307) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 6789140487533087719438) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900690) (lf 6715371526736136437776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 116561118134336) (lf 135801968418967) (lf 135801968418967)) (node (lf 1089988771796639890) (lf 882802294390292528) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 17114783927) (lf 7305793441184017317910) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3522833) (lf 9445480653445977653284) (lf 1122313)) (node (lf 10847144912192706764806) (lf 139648178307096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12685058221) (lf 1130484879725854732) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1153059509691744372) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3440961) (lf 8707908146763358076998) (lf 112711552966797)) (node (lf 26941055082509) (lf 117658348077086) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 747682760227078164) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 9445624753240890982408) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190542357) (lf 3309941) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 16846258284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1639370194458083372) (lf 114359142055956) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 101715094462601) (lf 98965710602256) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542185) (lf 117661435084876) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510330671253) (lf 1130511270958104632) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985321) (lf 129753378816036) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634616894) (lf 140749300564016) (lf 1204363)) (node (lf 10478164998020038606860) (lf 139647641436176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 96767426125872) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116066455) (lf 1071964473856475204) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110510650499205) (lf 3408159) (lf 7231952435987167510576) (lf 110510650499205)) (node (lf 31339370061861) (lf 7896026204447548293148) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325151) (lf 1130531059214909452) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 96766150443016) (lf 8523604055) (lf 8523604055))) (node (node (lf 86871016292486) (lf 3408207) (lf 86871016292486) (lf 86871016292486)) (node (lf 6936768500368374268044) (lf 7896071247040891846696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 16845553686) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 5829855753602429288464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1130533259848810532) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 8781541973183208931348) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 127556637229126) (lf 13221568645)) (node (lf 122606218043535) (lf 92369177608216) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558540946620442) (lf 16845438984) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1745049) (lf 1107994370387132486) (lf 1745049) (lf 1745049))) (node (node (lf 13624254603) (lf 3375405) (lf 9076680890955053170744) (lf 13624254603)) (node (lf 128104984289447) (lf 1277980) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 738675560569667598) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585337444088922192) (lf 9445471630853560107016) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 79724190736521) (lf 3539291) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567661961230) (lf 123156577386536) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 614411) (lf 1130533258909286422) (lf 614411) (lf 614411)) (node (lf 1908841) (lf 8781325797102559870990) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 7822122127965194256400) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329702032) (lf 1044926383417786406) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 130857722298476) (lf 4765048839)) (node (lf 99517145063557) (lf 100065759117336) (lf 99517145063557) (lf 99517145063557)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130537662458789992) (lf 2056413) (lf 2056413))) (node (node (lf 112709673787531) (lf 3178809) (lf 9445624786226239815748) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 100066161770526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276964839556) (lf 1071941932995690510) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 106114751733905) (lf 105564659515436) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886871749) (lf 12349300792) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 8781442890692871716878) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 7895963147455695224848) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9371909865326282195008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 936845489918836784) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 8560181045397803286550) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 22541666230281) (lf 3195157) (lf 9445561718239270469668) (lf 22541666230281)) (node (lf 100066833784966) (lf 86871887822876) (lf 100066833784966) (lf 100066833784966)) (node (lf 1564735) (lf 16845471756) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 78074452492296) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980976582794) (lf 3178821) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 7379472340983537303592) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 1130504671472320532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089971177462849682) (lf 139649520484396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436432455) (lf 16846323828) (lf 5436432455) (lf 5436432455)) (node (lf 130307833233580) (lf 135249863294996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268876937) (lf 100065222246416) (lf 10268876937) (lf 10268876937)) (node (lf 11511025036863824265240) (lf 139651667968076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 47834326425623) (lf 1130517868027969592) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007225) (lf 96768163708966) (lf 2007225) (lf 2007225)))))) (node (node (node (node (node (lf 90117) (lf 1153056760913526968) (lf 127554489745446) (lf 90117)) (node (lf 237595) (lf 105562780467216) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 139652204838996) (lf 101717107974297) (lf 101717107974297)) (node (lf 12617996332616565440534) (lf 1130534360702631992) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 7231916401692590342182) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 92369446043676) (lf 1384489) (lf 1384489)) (node (lf 516151) (lf 792718755963994124) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989))) (node (node (lf 2080514063) (lf 3342661) (lf 2080514063) (lf 2080514063)) (node (lf 97318390292621) (lf 6715425583125804515368) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532526851584983048) (lf 936833944576983060) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638241445) (lf 8781289767206029213708) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 7896071253637961613364) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 17181925504) (lf 5033746447) (lf 5033746447)) (node (lf 1957999) (lf 7305703368091958116372) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483101701) (lf 9445881521099734106302) (lf 129754720993336) (lf 2483101701)) (node (lf 990878240020267148) (lf 85772107743256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 138005219033115) (lf 12953526425) (lf 12953526425)) (node (lf 14430150809) (lf 1130538759554515012) (lf 14430150809) (lf 14430150809))) (node (node (lf 110512261243017) (lf 3178789) (lf 7674728336952530599984) (lf 110512261243017)) (node (lf 57727112224777) (lf 105563585773596) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705601592) (lf 1130537656284774412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321431) (lf 127552476479496) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175854089) (lf 3424597) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488437388) (lf 7896107275837910876200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490495625) (lf 1130500273559961622) (lf 13490495625) (lf 13490495625)) (node (lf 16040927463) (lf 7305739392490930634764) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238247673875) (lf 7822104113566684741648) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 1107975678689460260) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 9076734914359372414996) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 140750776959046) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 7822194189957278826520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 792718755695558664) (lf 2056381) (lf 2056381)) (node (lf 1008923978503880856) (lf 1071971070926241872) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 24740957888523) (lf 3457327) (lf 8560226100085774745656) (lf 24740957888523)) (node (lf 97318121808009) (lf 92369580261406) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266820) (lf 828747553117241358) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821469) (lf 7674593206973476683784) (lf 17248821469) (lf 17248821469))) (node (node (lf 114910844559503) (lf 3473761) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 7084360466799689891884) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 1107970730551590934) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 101164599672846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488019) (lf 6641539514444890226704) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 7822320312737077985344) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718232147) (lf 1098969578946330662) (lf 7718232147) (lf 7718232147)) (node (lf 13798700558169410289718) (lf 9445480645749396258838) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 3490059) (lf 135256305746036) (lf 10134610055)) (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4094074925) (lf 1130537656016338952) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3473723) (lf 9445669822222513602628) (lf 112709673787525)) (node (lf 11611234443) (lf 7896107270340352737310) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 1130538755930636302) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 105564995911824) (lf 7822338316140471222316) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912724033677) (lf 13288562758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 7305586274501646270484) (lf 1941613) (lf 1941613))) (node (node (lf 1261021641035644936) (lf 7527046280379342618640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515577) (lf 112163608428616) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 1071953478740197424) (lf 14295916693) (lf 14295916693)) (node (lf 17249001717) (lf 91270471270436) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 155659) (lf 1007723) (lf 107763951239216) (lf 155659)) (node (lf 1286299) (lf 109960827043856) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 2080894) (lf 12953526455) (lf 12953526455)) (node (lf 14430134423) (lf 891820488761327684) (lf 14430134423) (lf 14430134423))) (node (node (lf 79791760605869320014209028) (lf 3375389) (lf 7674674288259443916838) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 1040447) (lf 882790748511567884) (lf 1040447) (lf 1040447)) (node (lf 1008927826794610844) (lf 6124994647185017716744) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 87420906365067) (lf 3342663) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 7822230227550390878248) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 1130533258775068692) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 7822320306140008218676) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 1130500274499485732) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040935654) (lf 8560117993903508357140) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 4630618117) (lf 2105473) (lf 114362363281476) (lf 4630618117)) (node (lf 1302559) (lf 6346436649659320827928) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 698136016694919176) (lf 499763) (lf 499763)) (node (lf 1761481) (lf 1044943975603830854) (lf 1761481) (lf 1761481))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 9445624775231123537968) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 109961632350236) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118384) (lf 698139315632504846) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967038111) (lf 135249057988616) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361882121) (lf 3490135) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449485327) (lf 7822338313941447966760) (lf 7449485327) (lf 7449485327)) (node (lf 128107132035209) (lf 1130511268676403222) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 81373390077966) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832446984211) (lf 5829873768000938803216) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638441930791) (lf 7896107283534492270646) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 1130504672680280102) (lf 114912724066449) (lf 114912724066449)) (node (lf 1675403390463148084) (lf 91269531746326) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 134154378182736) (lf 1543577607)) (node (lf 10773348927599370633253) (lf 6715425574329711493144) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 2056383) (lf 882790748243132424) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 1107999867945271376) (lf 778267) (lf 778267))) (node (node (lf 42334217805837) (lf 3375413) (lf 9003056044246666379320) (lf 42334217805837)) (node (lf 128104447385737) (lf 94568603549726) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 891797947900542990) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 7231916385199915925512) (lf 843877) (lf 843877))) (node (node (lf 114910844559497) (lf 3162467) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941055115281) (lf 9371756731943835041836) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928820162573) (lf 16845668388) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 127552879132686) (lf 15638257833) (lf 15638257833))) (node (node (lf 118209782210711) (lf 86871082516496) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1153059504457252902) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 7231952421693516349462) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 1026919682631049348) (lf 112160387203096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953559221) (lf 698136016963354636) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 1108016360619688046) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 3350935) (lf 9002947965552190685254) (lf 95118293049477)) (node (lf 26941055131685) (lf 112160789856286) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200121478) (lf 16845537300) (lf 126458200121478) (lf 126458200121478)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944596496403) (lf 3178869) (lf 15944596496403) (lf 15944596496403)) (node (lf 7717969971) (lf 116559775957036) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 15570526312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933164) (lf 101165002326036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 84122774184073) (lf 7084360451406527102992) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 139651399532616) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416773) (lf 1130538758212337712) (lf 16443416773) (lf 16443416773)) (node (lf 2023657) (lf 108862657576996) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 129754184122416) (lf 1204357)) (node (lf 1286173) (lf 116557896908816) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 137998641618964) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430036119) (lf 1044942876092203076) (lf 14430036119) (lf 14430036119))) (node (node (lf 110512261111943) (lf 3490077) (lf 7674728331454972461094) (lf 110512261111943)) (node (lf 31338833174537) (lf 7527082315773431414812) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341567) (lf 936833944040112140) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 8559964864919107715080) (lf 8523620447) (lf 8523620447))) (node (node (lf 79174434898054) (lf 3457357) (lf 79174434898054) (lf 79174434898054)) (node (lf 130304007577741) (lf 100066832859176) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 1130538756333289492) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 108861046964236) (lf 7449944167) (lf 7449944167))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 891802896575283236) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 9076680871163843870740) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 135253084520516) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 7379454317788934766616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516139) (lf 698140414741495816) (lf 516139) (lf 516139)) (node (lf 15101239449) (lf 1130534361642156102) (lf 15101239449) (lf 15101239449))) (node (node (lf 1006739467) (lf 3260711) (lf 7305793459875714990136) (lf 1006739467)) (node (lf 128104447402149) (lf 116558702215196) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231119024) (lf 1130485979371716622) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 6789140484234552836104) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457605750796) (lf 3440987) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11142112670088564097038) (lf 9371864816135868874792) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 630859) (lf 1130517865746268182) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 6493929531958414721038) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546404981246148614) (lf 6715317483540607893520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 7896161326730020814902) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 1130512369261789222) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 108861718052886) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 130857453863016) (lf 2617368583)) (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (node (lf 1400987) (lf 936833943771676680) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136398098436) (lf 3424567) (lf 8560181070686570725444) (lf 81000834017453136398098436)) (node (lf 128105521160329) (lf 7379517371482252951582) (lf 128105521160329) (lf 128105521160329)) (node (lf 954875284611965060) (lf 1044920335231418382) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942183) (lf 9445525674049088651272) (lf 942183) (lf 942183))) (node (node (lf 936845489248256140) (lf 3228009) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766697) (lf 100067101294636) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114947084) (lf 11812429872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 8781388847497343172622) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 7084306408210998558736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 9371900858127027437632) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1130511270421233712) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7674728322658879438870) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13745036271623) (lf 3358995) (lf 6789194542823244169252) (lf 13745036271623)) (node (lf 100616656707719) (lf 139648178307096) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 698140415009931276) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 5460866824533992112136) (lf 6510321749) (lf 6510321749))) (node (node (lf 6346382602072256233604) (lf 3506497) (lf 9003056051943247773766) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 1294366) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801155093) (lf 3342709) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 15973179502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 127553281785876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893321) (lf 98965710602256) (lf 10268893321) (lf 10268893321)) (node (lf 35737953542169) (lf 123158993305676) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 891813891691561016) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105589) (lf 130852890460196) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 80273610948740) (lf 115457138711704186097745982) (lf 107764488110136) (lf 80273610948740)) (node (lf 85837127663780156267462668) (lf 139647641436176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416622761) (lf 138001057775643) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 92919001325701) (lf 3440927) (lf 7305739412282139934768) (lf 92919001325701)) (node (lf 26940786647049) (lf 100066027552796) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 1130533258238197772) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 101164197019656) (lf 6376054815) (lf 6376054815))) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 105564391079976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 738675561106538518) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 130851279847436) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 6198790635077291409424) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 1071946881670430756) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 129755660517446) (lf 10000375941)) (node (lf 855771350710796430) (lf 9371702677753190219800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 1843401) (lf 1130538759688732742) (lf 1843401) (lf 1843401))) (node (node (lf 11476787339) (lf 3391789) (lf 9445615772429915291704) (lf 11476787339)) (node (lf 101716168335497) (lf 139648446742556) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 747682759824424974) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585337444088905808) (lf 6494001586253917896712) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 97316511015053) (lf 3318163) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567661928462) (lf 123156577386536) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 15772262603) (lf 1071941933532561430) (lf 15772262603) (lf 15772262603)) (node (lf 57731139051561) (lf 9076473702282449567758) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 87421443301511) (lf 85771570872336) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229187940496) (lf 1130531060959739942) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975260759) (lf 134150485868566) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 135255768875116) (lf 9597689991)) (node (lf 125906229469349) (lf 100065759117336) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 1130533257969762312) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1108013062084804712) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 3211577) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 7896071241543333707806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 1130534357884059662) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 864788446778294416) (lf 105564659515436) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 112713566560397) (lf 16845832248) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 9076626824669780443150) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 92368640737296) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200348022960848916) (lf 1130517867491098672) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323415) (lf 8560226081394077073430) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 40133852274697) (lf 3227925) (lf 8560181053094384680996) (lf 40133852274697)) (node (lf 126456052383911) (lf 86871887822876) (lf 126456052383911) (lf 126456052383911)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 6789041405042750504968) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90671650296583557193433100) (lf 7527046293573482151976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 882790749048438804) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 9076734907762302648328) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3277175) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 16509747227) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 140747421515796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12416393365) (lf 7379562399781945344016) (lf 12416393365) (lf 12416393365)) (node (lf 11511056563710617518104) (lf 117661971955796) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 65426781003799) (lf 1044936279022436408) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105577) (lf 101166210285606) (lf 2105577) (lf 2105577)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 130853024677926) (lf 155653)) (node (lf 253979) (lf 9371810759746200797200) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 1753174) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 1130537659237564472) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 79791760605864921497911300) (lf 3375385) (lf 7674638259462424887334) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 92369446043676) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309023) (lf 1130500272888872972) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045))) (node (node (lf 139279) (lf 3162439) (lf 139279) (lf 139279)) (node (lf 130304007577771) (lf 7084360464600666636328) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532530700077006856) (lf 1130517865612050452) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443613413) (lf 5534689831825006821388) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449862215) (lf 747687708499165220) (lf 7449862215) (lf 7449862215)) (node (lf 909419) (lf 7231952420594004721684) (lf 909419) (lf 909419)))) (node (node (node (lf 4630585349) (lf 9445881521099733975230) (lf 130854232637496) (lf 4630585349)) (node (lf 990895282651873428) (lf 6641539518842936737816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416524441) (lf 135250333098102) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 1153059506470518852) (lf 15101255881) (lf 15101255881))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 9445615768031868780592) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 105563585773596) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806492703664705601584) (lf 1107970729880502284) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 17114603743) (lf 129751499767816) (lf 17114603743) (lf 17114603743))) (node (node (lf 44531361898505) (lf 3473749) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288686631) (lf 109962437656616) (lf 3288686631) (lf 3288686631)) (node (lf 128106595131529) (lf 828747553654112278) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8707800028486463782924) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650343447) (lf 83572547584016) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 105565330604086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 792724804284579878) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 9445795896623801139220) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 127557308317776) (lf 13221798021)) (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 1130500272620437512) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1130534362313244752) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3506479) (lf 9002947957855609290808) (lf 24740957921293)) (node (lf 128104984289445) (lf 92369580261406) (lf 128104984289445) (lf 128104984289445)) (node (lf 11953940565911115702276) (lf 1130504671069667342) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 141302345474257) (lf 8560036922513145774088) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 97316510998665) (lf 3490145) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477609) (lf 7527082324569524437036) (lf 4362477609) (lf 4362477609)) (node (lf 59928551710733) (lf 1130538756467507222) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059530792) (lf 107761669537806) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 118208171532435) (lf 6715326490739862650896) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 1130537658029604902) (lf 5839151123) (lf 5839151123)) (node (lf 13798732086115580952630) (lf 7231916392896497319958) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 140753863966836) (lf 11208351879)) (node (lf 1026919682631073957) (lf 109961363914776) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4094074909) (lf 1130538755527983112) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1153059509154873452) (lf 1728715) (lf 1728715))) (node (node (lf 95118293082253) (lf 3506491) (lf 9003056050843736145988) (lf 95118293082253)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 117661167575174) (lf 698140415546802196) (lf 117661167575174) (lf 117661167575174)) (node (lf 133056612319460) (lf 9076680864566774104072) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 864788446778294416) (lf 112161729380396) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306155323533) (lf 16845946950) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 7674521155976508391444) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1261038683667218452) (lf 94567664025616) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1161938600137375748) (lf 2089211) (lf 108863462883376) (lf 1161938600137375748)) (node (lf 1302683) (lf 112159850332176) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 137997836312584) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038151) (lf 1130512371275055172) (lf 14967038151) (lf 14967038151))) (node (node (lf 84122371432583) (lf 3391773) (lf 8560118003799113007142) (lf 84122371432583)) (node (lf 31339370061863) (lf 94568469331996) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523341855) (lf 1130511268005314572) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 7231799291609604079624) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3457353) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577765) (lf 7084369471799921393704) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 1071941933398343700) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 96766418878476) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626117) (lf 3408255) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 828752501791981604) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17047609578) (lf 7305793440084505690132) (lf 17047609578) (lf 17047609578)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 127556503011396) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 6641584554839210524696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 1130481580922486792) (lf 499755) (lf 499755)) (node (lf 1761433) (lf 1130531063107223622) (lf 1761433) (lf 1761433))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 8707800048277673082928) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 112160655638556) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545776) (lf 1130484879860072462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 140746616209416) (lf 17114587295) (lf 17114587295))) (node (node (lf 44533509398541) (lf 3539287) (lf 44533509398541) (lf 44533509398541)) (node (lf 2886000655) (lf 7896125290236420390952) (lf 2886000655) (lf 2886000655)) (node (lf 15638012041) (lf 891797948437413910) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 82472901722126) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447049751) (lf 6198808649475800924176) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 882796796832153638) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 96767089967126) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 135253889826896) (lf 2617319431)) (node (lf 10773348923201055662084) (lf 7084360455804573614104) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130538760359821392) (lf 680011) (lf 680011))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 9445777902016500924472) (lf 80999653353768227677749252)) (node (lf 101716705222793) (lf 7084360459103108497438) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377247941) (lf 1130512367651176462) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 7305703361494888349704) (lf 876645) (lf 876645))) (node (node (lf 792713258540826760) (lf 3195235) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416605713) (lf 7822239236948668891180) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 11141341222) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 130851414065166) (lf 15638241449) (lf 15638241449))) (node (node (lf 6715326495144419672198) (lf 9371657637358869921808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 7896161332227578953792) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 828759098861748272) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 7305739397988488773654) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 8560036937906308562980) (lf 13356032135)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 1130481581190922252) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3375425) (lf 9076734941847163109446) (lf 112710479093893)) (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 738675560972320788) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190509587) (lf 3195253) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 16846225512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 107762072190996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462613) (lf 7527082309176361648144) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 116561923440716) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295802005) (lf 1153059505128341552) (lf 14295802005) (lf 14295802005)) (node (lf 16577798329) (lf 114360215797796) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138823) (lf 70927023792239) (lf 130853695766576) (lf 1138823)) (node (lf 10478164980977407000588) (lf 117657408552976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 137998775836694) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650839) (lf 1130531062973005892) (lf 16577650839) (lf 16577650839))) (node (node (lf 84122371432581) (lf 3522845) (lf 9003056034351061729318) (lf 84122371432581)) (node (lf 57728185999399) (lf 98966515908636) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 1130517865075179532) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079))) (node (node (lf 86871083442314) (lf 3539277) (lf 86871083442314) (lf 86871083442314)) (node (lf 130304812884133) (lf 100066832859176) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 1153059503249293332) (lf 15638012103) (lf 15638012103)) (node (lf 7986815079) (lf 114358605185036) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 1130512369127571492) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395719213236274) (lf 7674737328758622568468) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000343173) (lf 17248821441) (lf 140750642741316) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 7527028270378879615000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516123) (lf 1130485978969063432) (lf 516123) (lf 516123)) (node (lf 1745097) (lf 1098987171132375110) (lf 1745097) (lf 1745097))) (node (node (lf 80396297311661228071944203) (lf 3309863) (lf 7674728341350577111096) (lf 80396297311661228071944203)) (node (lf 101716705222823) (lf 117658213859356) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620096901296) (lf 10403037198) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585337444088922204) (lf 7305649318299359805448) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 10035389090457605750792) (lf 3473755) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142328850567661961254) (lf 116559507521576) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 7181279307) (lf 1044920335768289302) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 6789077437138304417806) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279848181766) (lf 7084252365015470014480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912656949392) (lf 936839992360697894) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443416757) (lf 114359276273686) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 135255500439656) (lf 2617434119)) (node (lf 95119098552453) (lf 7084369463003828371480) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056363) (lf 1130517864806744072) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643))) (node (node (lf 86321394720907) (lf 3506487) (lf 9002902928456405270596) (lf 86321394720907)) (node (lf 6789194545579406164104) (lf 7527091324072197799966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026932878649892996) (lf 1130531059349127182) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 942187) (lf 7231952413996934955016) (lf 942187) (lf 942187))) (node (node (lf 936845489248256136) (lf 3260777) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318390276241) (lf 9371765739143089799212) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724082885) (lf 11812167728) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 6789149494732342476814) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 7379454313390888255504) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 891809493645049904) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 8560172038198548529174) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 22541129293831) (lf 3391763) (lf 8560081973902582349860) (lf 22541129293831)) (node (lf 127005875314855) (lf 7084261378811794538524) (lf 127005875314855) (lf 127005875314855)) (node (lf 12684992669) (lf 1130485979237498892) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 76974940848136) (lf 6510321741) (lf 6510321741))) (node (node (lf 7526974222789667537028) (lf 3522881) (lf 9003056057440805912656) (lf 7526974222789667537028)) (node (lf 59926672416781) (lf 139648580960286) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 792718756500865044) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3162487) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 1409068) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 16846274670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 129752305074196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416393367) (lf 7084369458605781860368) (lf 12416393367) (lf 12416393367)) (node (lf 31339638497305) (lf 1671244) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002017000365523092) (lf 1130512370469748792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007273) (lf 135250937036836) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1089541) (lf 115457101795695841518534718) (lf 108863999754296) (lf 1089541)) (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 107762542403652) (lf 12416622745) (lf 12416622745)) (node (lf 15101255893) (lf 1098986071620747332) (lf 15101255893) (lf 15101255893))) (node (node (lf 110512261111941) (lf 3473695) (lf 7674674293757002055728) (lf 110512261111941)) (node (lf 57727649128485) (lf 7379562406379015110684) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862534705) (lf 1071941932861472780) (lf 70922862534705) (lf 70922862534705)) (node (lf 1040479) (lf 107761266884616) (lf 1040479) (lf 1040479))) (node (node (lf 9346855575561) (lf 3539279) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 105564391079976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 747682760361295894) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 135249326424076) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309060) (lf 6346364587667236257808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 7379562420672666271798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223377) (lf 1130534359360454692) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 8560226080294565445652) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 130855172161606) (lf 11074117765)) (node (lf 999886538786652302) (lf 6641602569237720039448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 1130493675550572552) (lf 1548467) (lf 1548467)) (node (lf 15101141145) (lf 1044949473161969744) (lf 15101141145) (lf 15101141145))) (node (node (lf 13624270987) (lf 3440941) (lf 7674737348549831868472) (lf 13624270987)) (node (lf 128105521160359) (lf 139648446742556) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412128261) (lf 1130494775464869902) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321425) (lf 6789149491433807593480) (lf 15101321425) (lf 15101321425))) (node (node (lf 114908697059469) (lf 3375457) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 1376296) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 1130534358420930582) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 90169483231246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985504407) (lf 85771570872336) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 1490998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 1130533259983028262) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 135249997512726) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 134156391448686) (lf 10134560903)) (node (lf 125905424130181) (lf 7379562404179991855128) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 1071941932593037320) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130538761970434152) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 3277113) (lf 8781587035567761784900) (lf 112710479093899)) (node (lf 8560118009301034123400) (lf 105563719991326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839069255) (lf 1098963530759962638) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 9445561702846107680776) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944616) (lf 7527172396562072010796) (lf 105564995944616) (lf 105564995944616)) (node (lf 130305886871693) (lf 13154607172) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 8781713106670514438158) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 1572928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 1044931880975925296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323383) (lf 9002947939163911618582) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 40134926016521) (lf 3277077) (lf 9003056033251550101540) (lf 40134926016521)) (node (lf 126455112851590) (lf 6641584557038233780252) (lf 126455112851590) (lf 126455112851590)) (node (lf 532543) (lf 1130493675819008012) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 5534689829625983565832) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980976582788) (lf 3227973) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307651620) (lf 7822194198753371848744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 1130511268542185492) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 9445669789237164769288) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3309943) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579237) (lf 7896026217641687826484) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436399631) (lf 16510050422) (lf 5436399631) (lf 5436399631)) (node (lf 130307833036972) (lf 6789140490831622602772) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12416393353) (lf 7527136352371890192400) (lf 12416393353) (lf 12416393353)) (node (lf 11511056563710483300376) (lf 9371909876321398472788) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 52232641372183) (lf 1130531062167699512) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248886969) (lf 107763280150566) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 90119) (lf 1040507) (lf 135251071254566) (lf 90119)) (node (lf 221203) (lf 7527172381168909221904) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 139652339056726) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134471) (lf 1130538758749208632) (lf 14430134471) (lf 14430134471))) (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 8560081975002093977638) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 6641602571436743295004) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341879) (lf 828747552983023628) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 8559955857719852957704) (lf 14832803997) (lf 14832803997))) (node (node (lf 2080497675) (lf 3211591) (lf 2080497675) (lf 2080497675)) (node (lf 130303739125925) (lf 7379508369780556333096) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 1044920335634071572) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 7674512144379207122956) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 105565196386356) (lf 64324987297813) (lf 64324987297813)) (node (lf 6375923727) (lf 1130494776941264932) (lf 6375923727) (lf 6375923727)) (node (lf 1040495) (lf 7305739396888977145876) (lf 1040495) (lf 1040495)))) (node (node (node (lf 1409392645) (lf 9445881521099197104318) (lf 135252279214136) (lf 1409392645)) (node (lf 990895282651873420) (lf 86871619387416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7084382990303170461848) (lf 698134917183275016) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1843415) (lf 936857584546742342) (lf 1843415) (lf 1843415))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 7674737344151785357360) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 7527172387765978988572) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806492703664705568816) (lf 1130538755796418572) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321375) (lf 130851011411976) (lf 15101321375) (lf 15101321375))) (node (node (lf 44533509398543) (lf 3359063) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288653839) (lf 109962437656616) (lf 3288653839) (lf 3288653839)) (node (lf 15638077641) (lf 1130504671606538262) (lf 15638077641) (lf 15638077641)) (node (lf 15638257863) (lf 9445669791436188024844) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836387863) (lf 83572547584016) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 9371810780636921724982) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 1130500274633703462) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 64329148440629) (lf 9003083046053221351444) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1105927) (lf 3350935) (lf 129756331606096) (lf 1105927)) (node (lf 29140078370853) (lf 94568200896536) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 828747552714588168) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1098992668690514000) (lf 761939) (lf 761939))) (node (node (lf 42333143965709) (lf 3522863) (lf 9076734934150581715000) (lf 42333143965709)) (node (lf 101716168319113) (lf 7822194193255813709854) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 882790748645785614) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821457) (lf 9445480638052814864392) (lf 17248821457) (lf 17248821457))) (node (node (lf 114908697043081) (lf 3514795) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288670225) (lf 98967589650476) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162629) (lf 1153059503383511062) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353596925313064) (lf 108861181181966) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 100615985488007) (lf 7084261372214724771856) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 7822338327135587500096) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 1107976778201088038) (lf 14430150867) (lf 14430150867)) (node (lf 17114783987) (lf 7305703369191469744150) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 140753998184566) (lf 13355835527)) (node (lf 1026915284316102788) (lf 109961363914776) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4094009373) (lf 1153006725885853704) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 1099009161364930670) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 3522875) (lf 8560226107782356140102) (lf 112710479126669)) (node (lf 128654404575370) (lf 109961766567966) (lf 128654404575370) (lf 128654404575370)) (node (lf 126457260597382) (lf 1130485979774369812) (lf 126457260597382) (lf 126457260597382)) (node (lf 1876069) (lf 9445615746041636225032) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 13959913552) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 90169885884436) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1261038683667218440) (lf 94567664025616) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 31339772813353) (lf 1638472) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804037) (lf 1130537658700693552) (lf 14832804037) (lf 14832804037)) (node (lf 2105591) (lf 101166076067876) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 114361021104176) (lf 1106053)) (node (lf 1269907) (lf 112159850332176) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 85221547401228) (lf 12416639145) (lf 12416639145)) (node (lf 14967038103) (lf 936856485035114564) (lf 14967038103) (lf 14967038103))) (node (node (lf 92918464454791) (lf 3440925) (lf 9002839861568947552294) (lf 92918464454791)) (node (lf 26940786663433) (lf 7084360458003596869660) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575607) (lf 891797947766325260) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 7305586267904576503816) (lf 6510338135) (lf 6510338135))) (node (node (lf 711647915559436422) (lf 3375437) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915728511117) (lf 7379517376979811090472) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 1130534358286712852) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670533) (lf 3441023) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 9371846808334429126708) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407022094) (lf 1130504672546062372) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17047609574) (lf 7674728321559367811092) (lf 17047609574) (lf 17047609574)))) (node (node (node (lf 4630683653) (lf 17249067233) (lf 129755526299716) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 6715371531134182948888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1007677) (lf 698139315229851656) (lf 1007677) (lf 1007677)) (node (lf 15101239497) (lf 1130533262130511942) (lf 15101239497) (lf 15101239497))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 9002947953457562779696) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 112160655638556) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 698140415144149006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398537) (lf 3359067) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228177935) (lf 112161460944936) (lf 4228177935) (lf 4228177935)) (node (lf 8560226109437932765320) (lf 1130512368188047382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 6051207674188580175886) (lf 16040911015) (lf 16040911015))) (node (node (lf 84022336846697872777953286) (lf 6346382602065745772560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 1130511269750145062) (lf 123709085524113) (lf 123709085524113)) (node (lf 1675403389523623988) (lf 101165136543766) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 140751448047696) (lf 4764803079)) (node (lf 10773348927599102173188) (lf 7379508360984463310872) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1466523) (lf 891797947497889800) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 1153059507275825232) (lf 1007699) (lf 1007699))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 9445795916415010439224) (lf 81000833945388945089052676)) (node (lf 128105521225897) (lf 98966650126366) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840311429) (lf 936833944174329870) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 7674638242969750470664) (lf 942181) (lf 942181))) (node (node (lf 936828446616682632) (lf 3178857) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416572945) (lf 7896026213243641315372) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947140) (lf 16845684774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 135249460641806) (lf 15638012073) (lf 15638012073))) (node (node (lf 7895918115861830975622) (lf 6346436645261274316816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 1130504673351368752) (lf 16309182611) (lf 16309182611)) (node (lf 17114783959) (lf 7674674279463350894614) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 8781397866791225835556) (lf 7305658333200028598407)) (node (lf 3691323431) (lf 1245208) (lf 3691323431) (lf 3691323431)) (node (lf 12953559197) (lf 698139315498287116) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 1130538762775740532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552835717) (lf 3408193) (lf 9445669823322025230406) (lf 112711552835717)) (node (lf 33538393350181) (lf 116558836432926) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 1130493676355878932) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 9076689871766028861448) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004497941) (lf 3277173) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 15838961772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860736556) (lf 108861583835156) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 10268893333) (lf 7822230214356251344912) (lf 10268893333) (lf 10268893333)) (node (lf 31339772715033) (lf 116561923440716) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443416725) (lf 882806692436803640) (lf 16443416725) (lf 16443416725)) (node (lf 2023609) (lf 127554355527716) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634747998) (lf 135251742343216) (lf 1204359)) (node (lf 10478164998020038606868) (lf 1179664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526453) (lf 2056219) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92918464454789) (lf 3359007) (lf 9445777892120896274470) (lf 92918464454789)) (node (lf 57727112241161) (lf 98966515908636) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 1044920335097200652) (lf 17114325175) (lf 17114325175)) (node (lf 778327) (lf 91268592222216) (lf 778327) (lf 778327))) (node (node (lf 86871083442310) (lf 3359055) (lf 86871083442310) (lf 86871083442310)) (node (lf 130303739076749) (lf 7379562412976084877352) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 10403102742) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309074) (lf 5756068777307456864272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 1474612) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 1044925283906158628) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 8560181044298291658772) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 141304291655872) (lf 114362497499206) (lf 11074084997)) (node (lf 105014031999119) (lf 92369177608216) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 10402988040) (lf 417835) (lf 417835)) (node (lf 14295834777) (lf 1130537660177088582) (lf 14295834777) (lf 14295834777))) (node (node (lf 9597722763) (lf 3326247) (lf 8560172056890246201400) (lf 9597722763)) (node (lf 97318121824393) (lf 117658213859356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 16845488142) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695248) (lf 8560027915313891016712) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10035389090457605734408) (lf 3490139) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142328842870677880846) (lf 117659019165736) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5167996939) (lf 1130531059885998102) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 8707538820807587446798) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 7379400270195359711248) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 116560447045686) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734800) (lf 1130517866820010022) (lf 123159329734800) (lf 123159329734800)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 3227913) (lf 140753058660456) (lf 4764917767)) (node (lf 125905692598437) (lf 7379517368183718068248) (lf 125905692598437) (lf 125905692598437)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 1099005862830047336) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743115) (lf 3522871) (lf 9076689904751377694788) (lf 95117487743115)) (node (lf 8560118009301034123428) (lf 100066161770526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276696404100) (lf 1130533258372415502) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1594336947366314084) (lf 7305739390291907379208) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 936845489248239752) (lf 3309929) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751766673) (lf 7822284272944942678060) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 16845766704) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 9076545759876487626766) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 7527028265980833103888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 1130512369932877872) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310421719) (lf 7674737329858134196246) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 40133315338247) (lf 3522835) (lf 8560118002699601379364) (lf 40133315338247)) (node (lf 127004935774343) (lf 7822131141761518780444) (lf 127004935774343) (lf 127004935774343)) (node (lf 864795044384964764) (lf 10403020812) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510321693) (lf 6789032397843495747592) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59927477723173) (lf 7084324435803647606824) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 828747553519894548) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 8781587002582412951560) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3211639) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 139649520484396) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 16375832692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233612) (lf 130851816718356) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101715094446217) (lf 7379517363785671557136) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 139651667968076) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 936849887965347896) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 140748495257636) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 872488965) (lf 140203773386943) (lf 114361557975096) (lf 872488965)) (node (lf 121506572181645) (lf 7379400274593406222360) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288604825) (lf 130852286586990) (lf 106115288604825) (lf 106115288604825)) (node (lf 14430150857) (lf 1130537660042870852) (lf 14430150857) (lf 14430150857))) (node (node (lf 92919001391241) (lf 3490079) (lf 8560118009296671146032) (lf 92919001391241)) (node (lf 31338833158153) (lf 7822284264148849655836) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 1130534357749841932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778271) (lf 108860778528776) (lf 778271) (lf 778271))) (node (node (lf 26939175854093) (lf 3244369) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488486540) (lf 7527172394363048755240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 1130494776001740822) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 7674584201973245181964) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 1098968479434702884) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8781587009179482718228) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 134153707094086) (lf 13221601413)) (node (lf 999903581552459926) (lf 6715389545532692463640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 747682759421771784) (lf 1548459) (lf 1548459)) (node (lf 1843353) (lf 1130531063778312272) (lf 1843353) (lf 1843353))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 8560181064089500958776) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 6715371534432717832222) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953868503918762827780) (lf 792718756098211854) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17248821471) (lf 7231871349203642138632) (lf 17248821471) (lf 17248821471))) (node (node (lf 97316511015049) (lf 3408225) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 139649252048936) (lf 3288703017) (lf 3288703017)) (node (lf 128656552321162) (lf 1098963531296833558) (lf 128656552321162) (lf 128656552321162)) (node (lf 1621353597059760168) (lf 91268994875406) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 118208171548823) (lf 6198817656675055681552) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 139650191573046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 1071947981182058534) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 140747555733526) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11208302727) (lf 3358987) (lf 135255903092846) (lf 11208302727)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 1130534357481406472) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1153059508886437992) (lf 1827019) (lf 1827019))) (node (node (lf 86321394720901) (lf 3359035) (lf 9002947964452679057476) (lf 86321394720901)) (node (lf 8560118009301034107016) (lf 105563719991326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504451858438) (lf 1130537656418992142) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 97318323159184) (lf 109962706092076) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510062301381) (lf 16845930564) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 82473304375316) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 7084324422609508073488) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 139650862661696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1130531061630828592) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 9076734915458884042774) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 40134926082057) (lf 3162391) (lf 9445777891021384646692) (lf 40134926082057)) (node (lf 1035927981128999046) (lf 7527028272577902870556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592287) (lf 747682759690207244) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 8264916056523206393896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 891797948303196180) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 9445777875628221857800) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670547) (lf 3342711) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538930286629) (lf 100067638165556) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747471) (lf 16509788278) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 6789149498030877360148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 828746454143238280) (lf 7822284257551779889168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 1736788) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105529) (lf 108862791794726) (lf 2105529) (lf 2105529)))))))
set_option maxRecDepth 524288 in
private def p40066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c0ae9122a4571c5c3a1522985c20ce2913c70f04d517962f2866e8483110421d86a70481489624a8280a44705740e75221901a1e3288ac339100e445290fc8eb12b12fce2cb8bf2a43b00a417c824ca43705740cc5219816e044a90bc0b701ed44b6106912d0cdd482e0bf920aa42b1ccc140521386a6484621080aea41f2654473c43911ee239a906c98f11a72604469520b8d0e129a113c20b044d482605b80f4a40f084410580f4a40b25444b6c98512d9480e05b8110a4030b8c00d51ff875e09c28fec05909bd47ee454896f92c625ba8fcc44108a60c628fbc043032947d639786e4a3e709c48f8c78f10a547be0b2860b0ba147b615d91eb8e5e47a602f827ca3cf177c8ea51e5849a478e04288a5914a47864c28854919325e446451df8f1e253a8eec9051306214a8edc017003204428ecc50109ea31428ebce0507023442491c9811245475629191d38072135a8e8c6e5101e1e7433751cf801a228c4c18838a39b453412844a188fa12828e5c9831209472600380d0a38f0ebc58751c1901e47028e2c6ed09f613028e1c869114d47063cc866ea37f0e04377802d049d23661fc88af130623628ded1bd025a047c7a451bd9e02049c78a51bb82ba06528dcc23f09321e3207ec6ad0932209a07cc0f9002203f288fc495223d46b68d686b4a36f203435487df104946d61028485034a08c28d9c2050912042411951b1892620343e38831104946be35b91ad894a46ae4a2894711e508fe106823ea34f1a948d351a98ce61ac28d3c80d106646962498826896b1814424889a833b196c3298240832f065c009819c896700dc3868395058e09a2057c4b5087612ca056c0af001e02b28d1c05d015920fe02184d2907b003441f883ca3431d7429f51918172155c07b484180d6210246ec80d0f8e209432e87a2915b1adc40d89891279221e4c088869083186439884ea822f1c0426840778e060acc3a8407587920af413f4073809601340278049023601dc0398075025222b48c88f471f6640347ff80471aca210438887330e5e40f446e827907a6045a414c6ef0499045e08b8239037a20a43c38a3a91bb011c8cd903900020ab415a8feb11ba4072420c047233640e400091a104fa0a0480e82ad07aa3fac82086ef0e2a21028c8c11b0096013402480472322345c7968fab0e6a045c275915f0d56125411f51918256046c0268049008e46447a490010e6a468c8af48dd8dde21063a1895112aa20fc42088a511ba09341fd82e909360d828d1c117039613aa8d0c2b5233f0f2413f519d892e208a8cdc729057209f28ccc7130e89465e1b683d8a32b010c0cc48dba2f6236a8c9c983129d463e0ae81d2a3132034414516592c62372456c04b009a011c1d388ad231e457c7d548ad874e04a4095807500ee01340278047000240dc8068fff050209e436c86df0e221cbc39482ad207a40e47f586ef115a1d0c8b28951107e229412682e905f2462481d5191808e45da8c7d18f009a011c09591772001463e1d3804722bd463628784e6a317011400d51898ac21dea8c3c7070ace13428c2c50b22e525c68c0874290f3261443c4845908a25c28c1ccdb19b219ba8c0d17b12a145fe387804509a945f649d8900a2f72614452517987ca28b28bbc6130a1e13928bac51122e71c9c27351718c26143c274516f82ba452e0208399033122b638986ed0002452c3a180c912b20934423c847115902fe10880bea2c7031c0648a8a9143450c65f484f91421adc4278948912f458c44b458b8b1645b6425889ca23324f435b491ba232246a8b5c7570f1145a640682810e5e1ccc41451678e6a139a8b2d02922be3ff2449c6831125458e4c5893c831f063c0bf801a844b1a1c11251618e6a13aa8a8c20b22a1457e39a8280a2bb11bc258486992f221a28a5c7132295453e105914e922f262c48b48ff82ee23fc43ec96310f925764bc895ca2b71a042b75159930a23ea8abc73504fd249e4c58926a2ab223449f484b9096246a45dc987117524ae4a3892a9093212449451539256251c46a51518d12453e2378226a29b240449d88aaa1fb1a2487e4823901a208a8a5c0010dda452626091478e86451647d898512a1450e1068211022145063ab8778a27f1b8c3c4513d8db21b6c3c4513b882a4412215c42b077544e60768226a26f14f4337513585163fd2428c851119e0eea890c47b224144ce425886f026544c6477888d930e2232897c25308e20c62896c165047d44ae2df85dca25316fc302512788e60614253512582122722891c227044611cc0cc512186ce0eea88fc20d037a08fa88ec70b09ad1e3e4c188ae8f1b1e3436f878ea23704047a04115822a005408b494b932a128447ac84f11e9231e42788c6907720ec4a586d6a22b445440d511992ca264288bc339222b2644461c965118522fe4c588bea227057400d5111841a0902887c25905b54436476910b9316225a884c993113f251c44f498993162622883c43d07b1104e209910588d612aa881c6d7129e260c4a55101894a43fe4c4898b11d943f610580f1112711d4113484d909a224a436c203018a0864099888d130e21b2254c6910d6d089610581870449129e1058224885312a421484a6a1f7080c33b8461042d43e6102869508fe08c235dc53b0ad91ae635d86450d7143de1f6847b094d) (ReplayFast.packedGroup 6 0x86e101821a842b080c10a48f787ca448211ac205046908c61028230845f0814117481d900e207240cc8071031205e40388169037201c40d486391ee218a46bc8f711ad225647b889490e323dc4384861928e2182475c947128922264a3888890bb23ac42e48439276210a484c93b121121ae49d886a9073259441c491392ca244a486c965121921be4b2886e91d3260447448cd9302233243bc98710ed21ce4c3887290bf261c42f4911930e2442470c98b11c1056e4c5815a816b262c05a48cf9316233a234c96308d124be4b1897a923f25e448f4867930a219a006c98300191e564b4879491d3259c3ca465192721942472c9330ca1238e49a865091c324bc328487792621942234c8e908d110e6472843890eb238c21c487391c210e20adc87302b5218e43b815a90bf21d40ad40b590be02d2430c863016920e643080b4801b20e4006484390860032991c6e30ef14a6e105929aa6431cb4271523b83fa48ea93dc05924f5487637a921ca3671a7c8d951bf854246fa0cec4910339469640691a4a2ef01ac8bb517180d645c203bc72900ed224e105889282cf083c0b347a3901e1e8a410c80d104120964068824904f2034413422184160882111c20b044508a610582288ec320443b0423d841a08f2121c20d048508ee106823aa58f1cc4963407580d201d298fc065233546de24b91b681fb203407e515f80da457a98ec56309a94c6e0e58114a3470adc09f91a2a63306dc00d5317856e04fc0545315859a051405253138216006a988c71923be09c2191c05f056e09f218ec31d087e0c8a987c735261b145c273530b8a1a139a97ec2cd027e029249bc65108724bf449b53098bee1392983c13f24e94c1641e8950a6070064079530180c24bfe39684e687bf145c30883dea3271d5c3bb48af8e2e22bc8c9922aa51b1c1c94652fd928e239297dc72f0f114be61bd8198a5ef017c15d9280916f23ac45b528b854e1d02482c295251522be457890504e2137c1d385f703a54bd629e857287870f0c22c52f385221d12441c7930bfe0edc44152638072148c9274901a4c62402978c01902254bbe24d83fca47f02f408948ad8d2622b24a6c295247d220e0d987c3129a220a976c29523fe477e8ef8742a5d7004408952e9876217fc5d552e78e6609ea3c0c6890f014b963c987c312f6258c4aa873ea4731cc491c4921930e2482971c2b525ad4b86898849ea2c301ac8b052dfa38219bc2f8c1650ba117962f885e4a5171c6494a475b8eb64a2a96ec72b23c14b6e08e8084a5b301a41ea921492531944494898112654b5e1e49156a5ab02e433752d38dda4b463898740a59f04a404252cd8dd648aa940c73325014b2e8a2922aa43f217490f8740a593487c42e52af83ee4aba924c06b2491178e2f1866ea58f01ac30c84e8a47b015491e52c58e4e4b0e03084e6a53f0a4c026871f253d0fee152849d07f54b063918750a57f0b443a852bd83c20e1495b495b930a256a95dc0390e02475431c80aaa5731bdc2ec87aca56f0a4c1d788d923fd4ad617a86f30a9a4a4a959c01902314ac60fc92af806a02aa93cc70124f125ce45b87ad11d625ca956c6a50d9149e62f6927891bf262c46f8438a5571bf404552a98dc61e2a953c5d916154a961d6927aa54707e401a80a6a5431c9c28c84e6a53f47fc3c987c3129a22da94ec1eb01554a6e3438222a5331b6c3c5487f930621fa94bc6cb252b0eb4138528d807e4a32943c909250e1f0a949c7550ed94a460ac81b2a4931c9c28a9248a51f0edc92a927b24d349a4484528d8ad613522b4c5690ab619ba945c30501760b9a944c50b0ea12536475897e8daf26144a686d6a50f24ec4be4845908a24024bac98312e94a1605b813b02254a0e02691ff8e3e47fa045c7570ef50226044800101154a061e5827ea4ff009426151e18eae1e2a0f6c1ed231d23ee44688988f8b478447d47c18f8a1b4c3e0527d8e4e14542735279808649e293dc72104e101d63948074a4f3148426b51f383be0eb48f98088a4ef00ec8dd527583fa0b340565273929e1d02938c49924df1ab411f495992b222da91fc3ad070a236491f526d801e1c2c2f584d6861f17b40ca4303861e0c0c22c526ba2b2241a934c93b1169498e931873ca4cf197c2b65265862615ac07b513f8dd21d0a307c72b227e1f82305c60f0c1619ba931c93b12ad49868e5894ea4bf14348e9525d80da459a92dc7970e161b9292cc70b0bd64752002c04b036600140435257876e48fa4acc8eb12b21cfa78fc023003e3c7a92ac71d0bfe137a929d22b009e255c928c08710b724ec42d524f83e6017405543df8e62018427443dd87ba11141ef524d806604e490b524b875e0a5413891df0e89492630984e8a48f004c00781cca48b003c0e751f1a3e2021a921c6e12483019413e523f8e320154138523d82b207741d68271036622cc440c963110148ee169852d01590e9603384e687430e9421e83a0a2af01b48ab52398c22138a91bc6d70f7e25344c28976970f2e1c91ac45d08be2d220eacb3b105a2d020e8c1d5002e07428cec7d12339419683292351fde0a7c810523585460aac7f350659d463a6c1508e949fef41947fb83871ef548ce01e8262a46311fc34a91ac94ab0fd41f383f114a948be0ae81928f03006406e91228efb1e0436d877ca45b)) (q (ReplayFast.packedGroup 6 0x7bc0e9511380c6444aa3bc12f0111478e9e8812923c5057e0af8378a8eb216c4ab935aa8e709ac0788196a56701949c7514b8bde452a0ebc0632566075aa38c6ef00462154429917b0f1e20a4127846305c2519aa37c0230252478ca16546d8d5608faa35d38f03960462a34c08700e60222a33c719009a09c41b3848328cb0ce44618874a8c71c6497c5461810a216c4ab922aa8bf12740578b16a8bb1a94412545b80ce4bfaa2cc72328af1c0c3a8545582ae275a5d5c5d91755514e012898aa8a3216c4ab93d491c7456402680250dda20f426184c10a7219e42c6884b11c5513e032928aa89b1c643a148b986f6093a196c5f709c50bfe37780230e32012442a885322f61e3c414824f064e09c41b38463065a0cbc46f88b905fd4aa637092a8835f00f4133410790a621fc42a83ad02b2041c0d7544b8a021d12a24c3810491503e387940ea88f184c275544590b60212a21c29b0df20e1c04088a5049d4fce02093f291a31bec46854418d564442a1fc15501f10ff624e83fca33f01a48cf543d80821c341cc8268a87700fc26953578a124d5aa1cc025286f0214a1ac85b12ae4cc2a19c6ef245550c63758021285f07844c5542d8dde4f42a15c70f008a1362a14c0b92341509e9b08088a84b02149b0c85b26c1508e38b84f900465086377940aa83f1d7c173541d804a021aa0bc06d282d506e337941982c21742a0bc4eb0c56139aa0ac6ef0e2625c49e852d18dde4b4296dc01f00924b6a96bc2af25ad504e309850924595046160839504d1503e02284d6a81b007c389812b2817487c04254098aaa157ca03c60d0c0e19ba43ec87d049d45863099160a80b141c98e540383b6021aa00c6ed27f14ffe2f6883ea7fb1c3c28d931ca7f71c0428e931ca687010c9a1531d807e4c729fcc4c3098219e42df93f78aa6244c47153f585664eba9f9c2c90e064fc61c98268a7df01b48c253eb87064faa9f6c6fb09814f9639393e4a7d71be412753378df64cda3b0c53b0ec1236e1b683da87f3236c1fc487d90fa05da9f4c3dd075a2c3a9f3c06d22454f9628883a4a7c7050c08953e18e4e1d429efd3dd22461b64134826707160c0422c83c704f14f76184838f04c54f6e39a827ca7b30c0422c51dda3ba020a9ebc05f01554f5627a8740a7a7016c09c9218a7a300a4178824ca79f00bc1c0824ea79b14b401b82cb249d4a5602a9294a797184c9a053c9924623929e3c70d04d14ee601884f12772093a9e2d39d12a14f0e38791d4a7831b6427353bf81d215c20dcc1b902cd4ef6165805f275d4eee3818266a77345ec4a8922aa76f1cd498553b59206211c12753b38e324e4a9d8c97110514ebe394827ca75b1c3c13441a1834200329d5c70f04cd4ea61858266a74f00dc13153a5a37e4e8e3778970a74345ec4a8873ea73f017c15b80a4a73b45ec127539b80c24a82454c5410b6921f643e88a8a73300e429280a896230f8c1ee83ad16214e5e2f78198a6bf0eb49af5395830a11cc34484a6a72700c4377874112a245648bd84c1049a1504174924ca5f31bbc3a148d18062130c12785d325f115de46883ba8ae315c432b8576a6bb1e3c089927b00324d729c8c6ed25964caa9c7c72f05014e360ae931324453cf624a83da8bd325448ac85972389178e2f485e2835f05640ee81ae8e8f1d1c79e538b881212aa9c4c5410eed4e1e35a8877127d4e160ae9194a7071ccc13e53818be613629bfc6df0eed4df624884b0a6f71c8c8f053798a8e4712994c49708b11d1e3a39328a6ef223487d5375887e089a9b9c6e90e79241602a8904a6e3254439e536f8e5a13aa9b6d15912a21d129b5c49926d31ab488847478a2e1d1a9b3c3a726214d96340856ca6c71d5c92d536192ae1d129afc6ed26214d761d381d2830306040b3535b8dd61d0a995c02b26552eae37b84c295c72b4c57181a517552b4e0d481a715a54d660d484dea6af17b426b535594662c8c0d38ac0a6a70afc055535180721c0426a534f8cbe1b22994d3291fd94d3623784a6a697124411d534986de059a947c2bf00be02a2839d28f20ee41ac1489072a68f1a24111526ba4d6137a8f5c2b723d5247e48f88fc8e8f3cf47f6934126511d163a386cb0e894d16353823ca68717cc88e534180c2139299fc06123e54cf63568242a67714f405f53399b26365433753378a92130299ac6fd0ea14cce99886ed005e25448ac84c2a6631bb43a0532f8e5a13a2996c94f0e7d49a6934927aa65715248e253298afa3faa993c70709a94c963a687eb0fea1e8c37253178e461d44417913ca62b035400d52fd892a4bce3539110a5db20d405752bd8d0611cc11352bb892a444295bc54900561bb48a391c4a54b01740f980a6a53f1a0c1114f538afa15ec7a952978d4a20bc34086c8a51f4a3c83a828d20d94a3e14a82a720d14a2e397827ca4a71bb4915524b8dd21cfa916c73509d147ce39384e8820f041c41e51398cee1ad2891c2b504f9448638c924a931713e49294987852647ca4c2c20b2459260e105912290db119c43649818dd24a2a4bdc71925e525e638c92ec92d3148495d4967809a4ada4b2c065262d258e0199314928f016c97e4945875e4a7a49dc04d257924e602a9296926b0164947493380b24a9210bc203042d08b6102822c8467081411949318d1244e210cc2030431) (q (ReplayFast.packedGroup 6 0x365aaaccd7306560844106811919694a462fb83a70096076c94855578232460aaaac61107b5554eaa9832b064e36faaa9c66d0cc6196c3348cbb0652460aaa8cdad2a9f0c9c663554d8422083408c554b88fe128aaa4d549050a0a6c61f55499b0a0a3c61d5547aa8e0a741488d84aa8f365c1428db8aa8b1b4439f55438282450aaa0c20f0422006aa9fc7f1104954f60278717286d54ee14e93b0aa7308441068089076a046c0888c6a845f069c11755378e6a54d6036827caa670e54132553181960862478c8d311e154be408875d0cdd54b633b949caa5707140e4801aaa531a4c40382030cee21da881c3992a0d1d9e3b387652205547e17081052a3d549e24a86ab039608fa5ecc68f0d262f62873c67721cd549624a81bd0475548e35581bf0479548635581bf047d547e1a1848b0f0e4452a8ec495038e08eaa8dc67721ce54668aa86b4aa2f1674348867721ce455435b55158206167411988970d71544e35c81332a2321c44a4550f8e164d0c26b80ed04515436119950b912e1ad2873c467018a086286dd0db1de613cc873550989de13f476b5103a2061d02304c6090cdd541e386826aaa0b1f3c3548824830f061c94d54f388e653caa81c67927ed54063419126a9ff04243c38338a9fb039c11151178f0e445c40e54fb884620d425746a18846536a11ac6a1091a1ef411a54f988d6105425754f780ca09e2a7ad2c7245a0f62a79c185044153c63848266918f0ce4463858ca9df0584a76c79d0ba14836906881c846b06b440e910904694ab641992aca9d7538419c54e9882e12baa73c06904f1524e2109492a9cb1c2413254e38fa22092a70c89f1189537e1378332a9bb05a411054db88de12baa6cc8bf067123360739150917b233445e46a38d461b229c5c48f2715535e2ca86b0a9ab101c25554d381c2035c00d54d186da0e7aa67c65f0ae5533629e8573299715bca64c70709ad531e13983d6a98b21540415153a2a60eeaa61c0e902ad5306469889aa97f1cbc13d54b788ea52daa5ec989103552ee2e48166a9730a2484354b78d065222a5ac423095552c60728221063e0c640c194b0a9671a7c11854b18e1209a2a57c493106211b4a56c423095d52ae129839ca953039411054a78a661632a52c18b073d528e21180aea943016c08c548d91d61ac2907c2c7291945b641884b09eb30c9c1dc4b91a2da163246fc48f081612aa448c8070f7a0d9c7ac458b891e102c257454f8e62138a0cecb91177a2244236819d291216b42a78bf50cfa2ae22a7c89108da16bc2d683570a9e20d42c888df096211e45fa8be717fe2bcc299861d0212162c602454f912211b41ab854f106a12c22a7c89108da0d5c907854f18152ebe34e85331235153e248878715e622441ab846d241e12442238b910b5a16bc2c8854f027a1e340848f4c8a9f1a8418f87630212153c2998bae8a9f163448c854f175f189c5d7454f9222153c362c4b917cd0676448846d06ae483c2d685af0b2219c4362867f033a12c45ff8bf517ce302c5798787088e1a7429984b90212163448c89110a9e15440608763063d527e3c3881a8b171a7c0d684dd0b1608d2a4ec16f042d5246923924e9237206c48d858ca41f124c41984b09ebb20d47ae4891906a22425d7cbf7175e2f8c5f88ae9090a1a743c384dd0f7a042440e891b0b1d3c0e0c884a691bf1244258814325e522463188890833b12440ce814309612246448846b172216b42d786271e062ebc5f18bed17e2120c34b8417095e124c5fb878711be1ef4495881c9ebb105c0574f03912211ac5ba8417015e12bc0a181490922124ca3f8af318161e3455c81090f0e032c7814f59a41e2072448c5ad11222fd246fc69d09ba1ef42df860091971a0c9a64891a9222dd42d6877d172214cc5de8b9718160d9c231889115721a0c2378227094e04f40a4816911be232c41a8463181612c4057849107c61e3457983890f0e04247ac82f31eb9237e2438807106a12c42488af305c2081446f48918b5e16441098891293718c45ff54998f7a2062a48d49116ea16b42d785910c622fd45ff8533172e224633c8be7157212e4065949911221542a4cc4630cf2032ca4bc1750435525620f949386b202baa48c83309261a0c2378227029212c2908c359106a4842a47d13d2581244e394827a918f231c48e489192262242a46c037015524ae4958992a91714fc337548981ca089aa43c319290b0b943bb548380864c9a882c48f07fe441273dc04104c52e465c8840b25d92e46247814325e62bcc41a814928fe2ae4084848f06b216bc20584af08d6052c0a185ad29062f8c5978b911cf618fc5345483891e0d642d7840b095e11ac1ab814b0286520c5808b5f168e18fc5228e7b87ea01fc73d54838292050c0658f00a9031c0c132547f8d06453aa3ec26504c61b64007827ca8f71a0c11353d180d613927e0c48f081212ba760c86f11393a2e7e08ec100b2015c7454ec19f823b0402a8e8e9f83012c026804f1f814e5e37d93d0933304244cc533f8e064a2601b826690eb0a649e848398a324cfa29cc70125110fe69f5838307f10ed6024812301010ece0f093cf114a0222177c15d03de00ec9cb421f8076066c105821f0cdd0bae42a885322f61e3c8e5824d24f6137c17782eb076a0ecc0d58875107a14e441c547982ba) (ReplayFast.packedGroup 6 0x11041088aa700a206844e0918b0632459a4e0c4ed25fe270427f84f92a79270662784f118950686ab480510eae2a9c2768d5308a6083c220821119421c1c8c583190342309c61d8c5305e200a414e942d09ea229c627886928b630acaa385410efd068622084530422083c5538ca123160c6402884ed1aa60834154850109f256f46498f1f1fda389c178942d28b64cbc45188ab02a2333c309885b138202cc0248d3103420ed2028caa7041e08440288c2f2316328665084ff0a02383a650cc5309f6312a617c051154e354c108820d185e31741958c2b02ae043a617c20f04220aa427f850109f256f47078c931e3e390c7f68e27285a22ac42d83291b6a504c00d8d31008655f46814051954e13b46a9956900a230bc27f84f91a3631ec6458c8f00461c1c2b0948309a2553463785eb2b6231ac6508049288607640ed95c09a3730cc6b9954d1a365534ac98043260a0cac6555305aa9a0aa4982917b2b560cac65c53058252007c42a957d065632bca09955298670aa433686630cb619a499c8e310dde50b438993a0985f01446a98c2718ba30ec38986ef053a4e84a164051954e354c1078211231654e46138c5d18961c4c2788c4f2a9a30ac028828305224f6c61f40518422083c00d8041185e02cc8c58c4b00561bb48bb8c3300a20564982873eaa730844107918b1aa613fca1cd54d1c32346e1958cc6954f354c1078211186e0aa468d918b2872007c0949539154e55d4027808510b6255cad655b7a5a656ce2c48cc6ab5b35cc9698d5c954f54e461b8d53154e0aa4108820d2b6604640a655a999b2343469d832702b2076c6df81b3074e0a02ad3c049009645c465755758252007c108820f23160aa41068e311c164b4c376895112ae456442d84c328d202142e981d9009a012cad08db11a5a33fc0e681e12ae954e65538d1b2a7230dc6a994392ad20844107918b2a7a1d5c09482a92aee56dc388878aaa7b55dc7055539986e354c68d94390252007c154804f284950e66a99569287256fa8b3c7072b51346e5538d53186e0aa439c95691a36007c09495392a7a143c592916705b154e638b804f2846021442d89570e824cc437386eb1b22367c28d85610bd6134268dcd53055231ec37780231a3656e4a1cc11b228656c268dcd53055255dc64e95b30e26046c3a092c92a712a9e6a98c37055255a4ade8aa7287256fc63d86ef004654e442d89570e821c4438a95ad2b4d2a9e6a98c372b862a9c336865b0422083cae1918b0ade55a43848c371aa656f4154801b1a361d5c3bd825513b65716aa681509a37354c61b95bd1a36570e6a98c372b8a54f4ae18d48ab8b0aa4108820d009e51bc7f6857d023232e2a9ec2a90e7219b4331865b0cd24ce4a379415009a01240258e311b62332c696944f271e39ae1e482de9713382ca118d90954f56f415487390cda083c32d8211231615bc2978aa71c16383c2be954d198d2a9e00f8aa72a7a389a553c01f041e082c108932b0a924adc4818b1f154e1c5c42e801b04b251a40208b8902de33fa68dd5c30552083c108918b003601047358e1919f6466400f895112ae456442d94692afa0764acc8d1a9cd7007c1548e6b12a2255c8ac885b2b8a4caca34957d03b256646984e6ba5a64cc438887152b5a39aaae2c20f0422462c00d80411a064cac67d4d1b841e084468d8d3123164cac69455c3803e0aa4a16946f11560124025885b28d20764acc954d195d54e6a9c808503b2012cae055bf855250e410782110e12462c00d8c8b003a010463795bf2a7255f40ec95c1ab3231caadfc85510b645644ab8bab25a64cc46508c9d0e2a1c643ab8ca518fe1e5c8fa5439841e084464795b90e2e013c8c59439191556f60978129192556ee0948c76ab7331ec6479423809e508aadbc01f2662255c42d95b5810a013c6b055b3a286143c6a984530882112422795b113aa554c39a8281245a45c430883db055e101c18c89fb06822782ad8c123025231aaad7c8250f1156b630884eaab570a74a1655a98ac2022aad3c2a9194a368ca3780492a9a3382ad2d5a50e5e1cac6e355a59cd61ccc6df55a3809e137aad0c20f041601040ca559f8732066aacec75723e9566e3839590a3bb477492a5599841e083430981ceab2f1bb43778dd1008a3622acac7150e8551d6a3a8084ab271c1c28d95918ac21352a9fc7c72a7e1e8aac7ccbf0b12378aac6c589197d5626ac48dd4ab1737542bd8dd8ab1337642be8cbeab0f0e041d78b02ab0b20046e65583914a0202ab6d56d243956063fa839eaad355a46a9557f825a15244f15569aad235baabec04b03b60202aa3c0b3023e03425b1cd6109e235aa520ca411513025c4f1812d1acd2906abf8039006e00d4abe820b15122becaa3944f2b0229040b78171168a1ed45b15581812a46f44f1557f807200dc01a87f52afb082c54484410cb6113c33483a30bea2d140ba8b62aaf713c4915557989da1d12abbc72d231955a6ab48c76a8c3013c37482a909f25182abac3c91be555ce2a684ff098155c69b092daaadf13b4280945b1c5555b6455885b28d155ae08c8ccaaad3110417a8453063e2dd2ab3c80105a9559626095638f8a0212ab0c96122fa1302aafc3c9248d5576107820d03b207840ed8d8d1a360f240e6555b8d2a5432aa4cc3b05065524154827d0e52)))) (q (q (ReplayFast.packedGroup 6 0x2666a98051140e27848e18b5d05060ac4733930f0132554453f40998cda354c0288a070cb627842b791c316ba110422982b106320a0c733930f01325502987c20f04221cd400d809d09cd399e6498e0f1c8638f47f693970e261bb49d04b5d9ace01441078211146a354c0288a0723864c3c4f0845308820c64aa093db0cda196c2b7809882d7384c14e8d90813305ac73385492afe02645ae84ef09f638aa733ce671c154c3eaab930f2a91555e01b9540a61f555c9878a7eaaaf136c0b5955185e215ec6cd554999260bc47f64b099612322aa2ac7292669470e028852d140e1ca402882bf266a55a2503d54d140d33de286945a94ff19b4331865b0cd2323c1789338940f29fc6b380511aa655a4503955326f6309c67b95ab115645f44f0932b2aa133de6698c4b864e36e2613cd85064e32e2503cd5318fe0c9c63549e1841e084401c801a936f281c4db80cb13c1275e04e8099135a275c06589ce96130bc46c84aad8afa331a53fc211041e014451ac03700350146108820d238657040288e27184e390c08c8589199d034eac19448818719044cd4051818601448e195c12b8e55a451a8a7f0a92034a53fce0b0af64dec70c4a358186470c2a080512b82571cab48453041e1104108820d23160c649558a351c6215fcab54a358cda198c32d8669042208342bd857d2aad05ae0b58c8e93c7083c1088d1b2316520a061d56900a2470cae095c701864dec627857b18b912fe37e9140818755a46a9805123865704ae386fd08a6083c2208211018613dc27e8e0b23160c6425f91411c6112fe108820d065655aa061d5c10186034e0698c8e82d715ec64e40d38afa553463540c39aa601448e195c12b8e55a433684530882196c00f80d3048a312c18c80c30ade382c9558e668187470c0618d5301a611042298245063256f40b595c513c505ae10782110036110422982450632354c8e195bd099657144f040d3a3860144ae095c72ad219b422984410cc6196c33480d306324ce437e857b2b9d034e061801f1aa6470cade956900a25704ae3866d041e196c108918b0ade034c0b58283056636c4026808510aa219caa3832928a905ae108820f041605ac57d8b1f14fe006c020825f19fe2c240b78175146a18dc595416b854a20046f940d3a3860844107918b0186007c6a995bd00a25704ae3804f02d6241c485915910ce2174aa380d3010a020c141828f054a07642bd8cf7097e174c0b895a1155933de70c8cf7198d2ab65568cf1289e32aa0b5c04f0cda470c32d8211041e462c2b780c3003e354cade80512b82571cab4816b054a02142bd885510ce551caa49455841e0844a2a92ab04aa006aaa4c66d2386196c2b78211041a275c08c815099ef513c6d6416b82d6200467b54558cda198c32d86692a91399e2bd8e1899ef013c00f8e67051e36a4ae58855010633dc47e886928a933de0ec8211041e462c6f7820d098212fc36585d32b4656842fb8cf7039e076c69255cb90ce5156aa38cc3289e15ec7004e678422083c8c58def0416021457d8a7f10aa006c8ac804104be12fc67b8175161105ae164857d2a9a330a061c01f1aa6470cab480512b82571c37e866d041e196c10882e905e205ac42a9159018651548c5856f2556399c16495cb1be5399e108820f231655040208e670af637cc7058cff2a662eac71a4e679c322ab47008bab2a66399aa2ac66d0cc6196c33495cd2671030e0b588551aa60bc4174801f238655a402895c12b8e1bf41529455018615ecae595cfa282366aae6c57d2a9a32e2ae5c57b05d219b410786630cb619a4108918b0ade4aac2be9549aa9a460a061d15905e20ba4336820f0416196c1088d93231615bc70592ab098238c437b83291c6a36c461782b319fe29fc061816ca8ab354c15291c32b7a0144ae095c70cda083c32d8211009e01346d88d9323160acc2b7945482d7354c17891c32b7a0144ae095c702d6013c026804b1b62364c696954100ea01046f98cff054a0784044416b9aa60bc400f91c32b7a0144ae095c7010a020c14782a502d636c46c98df300ea4fcc69681db19fd05ae6a982a505e2083c108857b02d6462caa4416b9aa60bc4174805123865704ae395690cda196c2b792ab1c3205ac556cd9b1c024fcc686416b803e082c55680c302e205ac25f800d11f105b68ac883d02da12faae3ce3d2b8e38aaae4c7c5097d571e108820d0afa046466955c180a249f46b54c4b89fa570462555c39002311a3f6c6fd089e19a43ab86e50fee1fb43d155c1a29a4cda8e1c051238635aaadcc2a51bf5470e220845323860c646138d532a9a149cadc55bf9b7e36c4addc589197556e603b9552ab631bf49bf8750a907007c0128c8aa387354c8e195bb290556b66ae84f31ac1520e6138d532b5a5534a4155adaa9a354cabac14d2a7b2804a9cc34113c9520e22484412aa61ca413e82bd095550b671a8e670b123372997d305190e37cc6f78d8d009e1bec8f1530585360a946c651c3984e3174aa68c2b0b1245d46275103a386034278fc441089e5204aa08041073d34c6202839e9a37008c00f8c7a98970a6c9cb4c2f8082440a613c0511ad61facab487570cc6112455387fb10492a9e3918788834313b42278669154e13cc0d08e2a954f13b422786691c26068639193250ea10146ab48453041e) (q (ReplayFast.packedGroup 6 0x577c7f694550a2a4ce4af68f52987f363461d8c3f050e311a584c9e3013a36a44008b089b530a0c336865b18bb567c186803d008a575a584c2831b52550caee928b18ba2c24af8857f2a6557766d4806d2bba314c627857d18555776af895ef0afa54ce7f682a31c793c7e08c814e9c03010c1874c5d98a630ac2bf8c5c9b535794af18c5693c70a0caf595f313c6149c6d495e51c021b6413e4e01abe60a0c4f185272bd636a4af295e90b564dfc13e4da9abd2278c2d5830d0ef935deaee8e0093c757ccaf595e902920a0c6d487092b3e0c3402089e310021fd478f49e3850609941bd8211041e462c4f18d5d1ad633a414b82ab09fe35346ac92812a6635f46bb87931756211642292b89b5357acaf395eb050636a2af9d5eb0506003cacf95f32bce36a64008da8abe757acaf48283001e567c0a185270a1e5794af795ed16121624af8ccd3054632e2af7ce2b0546364aaf6c72f23c157ae04e8c36abd3027461b82832bd21c24acf830d008209941b284170882113c1cf87f51ab20aac6b555e98506579c40085271b5351546c6cd8d053e0a4c6c24d8d9b520a246c655e79a920a8c6b54dfb9bf60a8c6c655df8556577aaf2d5e51b720a246cb55e5852e0a8c6c255e3987e0a2c61d55e185420aac61d55df98ae0a7c6cb409b813602b2aeec5891985576e0f580a4abb31c2418b826695f32bf45b185891c850276aec8283013a1ca42969334813b353404e8d5905060a341438af8abb302741418d591ad60a841538af99a922be46a9409d83fa027257dc565240d1fb68a18139027e014204ec09d15f6576402d805f00c2017468e8d21195e34b414887ecabb32becaeac051006655023f6cd350fda162469d4afb85062be404e820f041a345c02e81cd0792575257cc0372b3d02761418afb001e007401c8037006600d40288af90db61b7caec82e918ee35246ae86fb013a359c2a495db04a222ac8be93ed265613b43a88d6aabb733a41c387f91aed576657d800f0066014401c8283013a19b432d95d695f32bec1418af90cda00e432d8033001e014404e95d78ade1df204ec14b01394f8637e93e095f32bec1418af9015a003c28b85291ac2450c6b3857d19692be657d800f0066014401c866d0cb6052c1ab856f15f21b643bb4af995f600d401b800f033e0a0c220844f04fa1ddc38283a315f12beeaa0805f15f657564008d491a9a0a2c6b555d38afa334a57dc2830e12567c133831715f55746395878a95f7014402f880115f5567e18694f0a8231c34a0845f38be6567a43ec6f9070e21f2ae7c801073d14e63938538ab9b1c0c162875090af21a442b55cb914a46fa4f6c9dd019627b2ae3c03f0ac6481aae2c147006602a2ae0c20f042201b400d55bd8df600c48f255918556077c0445583a2fe55fe31a942aaadf0a24042556b80d20f2413c55698512140438c9420aab3019caa6555789ee55baaa8c00f0231247e48f84c0aa931ba414b8740aa870844106943780ca0462a06cca1286e383a9edcdd91c860ca46da53a3a21a128a987cddd09f237528e1c1091581399e5b18afc990f23bc24f4c7b8a021bbc151940c96c715fc5aec57d1c612c266cd82a31ca52bf633686630cb619a466791830af6332a57dcd531ad60a446a6430f841e082c1874af98892113c21387ef07c12a265448da5055236e2544c28f052e3772543d2c9130128d61528da88fdb1c8c3f64a078e5a478204cc54311c1025e0288d5318ee047c0948cb500b630da028c09900a214a404b49b78ee61b9204bc051041e084451a8096813718fc2dc4097aad2014404c816b1aba354c02880992ad205ac04d8283012e31dc2a0802b1a920bc49cb88a710d2551c4db49d780621bec63d9396936f550c65a4097aad20144aa0809902d6026c04b85b4933b366c2c48cb882d71c1c01c851f2b21027629480ac81370274220845300a2550401b8319013602646a9816b18ee3574178852915f22d8c97f955882d700dc6a4409d80a2550401b809d1aa60a746a4409d9ad6026e04c80512ad2114c22086fd0a561d4436f9541006e0c643bc409980a255a4336865b13c215bc04c809b013a2d7471e409d80a2083c1088a350136324c6a98a0701320274a278ccf023e01444f08e0f2ad21d5c336865b0ade114c220820b0cd20c64aa48fed053a550457d803513ae2be425c877b15fa1c142fa409d80a2281c4f0809b192619b432d856f1aa6114c107844104220aec15883192a92006c7f68df70882082c2278035012e340c1cd8a8907022a1c06389dc813719b432d8051140e27842b78d5308a6083c220820b089e084463b812d02d60afc15d82b10632006c01a8097013a026c1cd89b7190e13ec5848cfb135e26740b789dc990f384c6cb82f12afd31ee8a684c094834e8cad5416b9aa62904ab4866d0cb601444f0856f01322d7463b812d08a6083c2208211003600dc18c8c7b02d64cac48188472b5635220b5c03704162c240b589d715f131ee27d8b0902d62c02520d5690cda196c02889e10ade02645ae8d5318ee114c10784410422384c2a4801b006e00d418c8d971a0e0bc45204b5d8eae1bf43bb409980a2281c4f08d53041e082c8e18b5d05060aec1588e67013231ec64b8c9d1916321c01886ef09f64b4c4a8915922f6130c12791bf0ba60dec63780350335) (ReplayFast.packedGroup 6 0x3d407d813d18670c5c7f64c258aca15ac7074c0f9ade083c108801d004a008c53f85870b1224d45b1c0650035161e336820b0cc6196c33482112672161c7054a7f8416084470c85871b3524d61058211198e161c65c48e3803a238a2c1c13d22850c3e0d5830f1baa378c2c48583197d238e01280231ba236242c3c56b062e03ea2c1c20d2b1604f408a430f861e0ca46b9430f835602746b7820b042236c46df94231b0a0c5c01e80fb0aca15ec6da41ab813a35bc0288097001e011c629858300ca0c3c2c381ab18fe36c46df801f0af602146da885b12ae564c6d441ab80a2160c032830f1ade314c2c389350356007c6418329193906ae38c8051008e003c04b809d1ade021442d895703560ca4ac59593266237420d5c051008e027438c8097010a214c3c782712396215403180ff001e01c46b78201041a38c469d8c1f09be1a5c2fc81ab022a055c2c8959311c6386249acddd1b720ca4729458780a2003c61985872a6638aa2c3c4f916c50c3e6298051001e35bc1878587186653145b18e2a8b0f160c6b7875700a2018c0328c53008e025c04e8587126a323c6d88d2d003e0214429878f24ae574471c4935813a025c028804718a6160c03280631ade1d5c1878587001e31dc6b7875701fe027400f808510aa214c42d878f2396255c49a8d1d2ba2350c96691ff1a7e1fe469249358e2e137c34b85911ade1d5c3c1809d040249542fc893524f606acae88c2511c6564c7104935813a35bcac993311b590c3e6b7875700a2160c031806518a6027453f830f0b0f38ac6dc8d35126a574472d430f98a6160c53f8051008e003c04b809d0b0e22d442d80850112520c00f802103b20c3c6374587813a314c2c18d6f0eae014403180652ba2161c6d88d2d24ae38e22c3c0510b06018c0328047001e025c2c34a7faaae38f427c8e268b0f02746b78587003e29fca998db91a6a24d472d4a7f89f250922c3cc9718e631fc65284f91269160e6298a7f0b0638ac6658dd51ade0c9c6d895ed0b0d2d8e2808c0f1c4d161e6478ccb1ade2d8c7138587181f13b427f8a891c15161e04e95708b0735bc53f870918a60144023800f012e027462584f91976160c00f808510a6216c8e58957181e161c57e8cd92b2656da2c3c04700d232bc92a8ce10e2e35bc384809d0f061d5c2c391f519ba4f52607c05100d235bc2be85890b0e57b469d4587808e35bc38492550b0e303c13695a5013a35bc7078e431c961d5c92d92cd1c8d303e13695a5001e35bcac98e191c421d5c3c487c723e9161e04e92528b071c5c27c809d1ade08046078c6b18ba215442991592396137c2c185870afa324cac994832802322a65dc051001e35bc65d9483003e31ac2be9593192532ee038805100de1c5c27c8047012e02746b7866d0cc6196c334820d010a214c3c791cb09be17dc6e68cbf19760ca493d9183074e1d5c0e88cc32ba23382661c08510a61e3c8ff81f51985373627c871700a2011c04b809d010a214c8e584df0bee1e3c42a915900e201bc0078d6f041a16247098de31b4a1d5c93d83a72ba207446f491ff03ea3732709c4f90afa35bc19395bf1b6a1d5cac987771b5a365e2a08d1b8dda1302625c0511bba334c68d8d3500d2312a68dccd300a2314c038819f00de35bc2c495ed1ca529fe6298051008e025c04e8d6f1a3630cc042885522f6365c7158dd514fe20a46c94d9780a24c1403882d904ee025c04e8d971c26508c4ce4e13a3c235ba6cbc05100e20b6413b8069012e011c04e8d1b1ade314c619808510a6472c42a917b1bba365c64b8cd31a6a4e5c8f1858924aa384c37c8e531cb64d8c72b4c33a3f20144007930f186613e4a99d4c509ee38f2619ce2b191e140427f8e271c16459c61954c589f213ccac98e12a713563c6ea5305813a025c038814d13b53d4e283959a9bf7377427f8dd09bef0cc465f4da99b7236fc9698dac9b1b141c5444d21999e341e1938db499bb1bac3cb8cdc99eb0c9c6a64c5da5b631da629cc5300a2019c65f806d1b4a0cc44f18de298a70144033806d13c6554a544c56122fd278e5038d6e83431cb43c5409d9ade0a0c4f1809d2bd62a2462e8c5700a201b4141809d2bd631743848c5700a2003c13382e918a609a41c98a8900ca01a4023809719ea0aa46838c971a6a334c01081db016638ac38485890afa394c71e87570eee15042b080d10342219ca624cf5813a57ac544828318ba315c02880650e12003c13382e918a609a41c98069008e025c9878dd5197e33d46418d210166162401081db1bc6020c3ab885510ce4e240684c5d98ba37741518d8898bb0aa414d8d9698a7314c15582a91b99314eadc8ddc946b101420e81d0813b314c04e8c370e52200462e8a351b49317614782931b99314e629828318ae014400786fd04d22004220844f0fea0e7c99a86350c82568262bc03d2bb1314e04e8c53188630ec04e82992b85314e6298d8910024c12629c29f05365612627c0412b3d30fe022959e93c7278c6b74c2b92de1eb2584cb092bbe37ea584cc472bc2315a4f1c66d13c6196c584828318b92c2658489e3013a0a0c61f95431b1a314c6158c472bc2315ca2a85150afa313a6c6c9e3050602745848c3f2a8636346fd8cc31bee515428a857d1be536364f18283013a2c2461f95430cda198c32d8669053e))) (q (ReplayFast.packedGroup 6 0x2e24036879700e235bc10588a110aa214c8ac917b10fe307c261840d2a9a55dc7f6882905d250fa206c06d2b8200f43768a7f007601c41058c112a6e457c16f840d079230646c48dd9049e143c0ba8a1e98331cd4405806d25a6390cad4850f0bee48b2608c0ff108d228639a806d010a55344054847a5a6160a405c0492b4e333a2c1c66d0cc6196c33491830b06390a3cbc1ab108e202c00788a12a9a1e5a5c4c00f12a2255c8ac917b10b6130c04280890096076453f959919c929fe5c4955c926b08346c88cfb0dde3864389874112a2255c8bd885b237e0224abe8def03b2557c6944797801e00fc49a803d007602746b78a7f1b2233ec66386ef0092021442a885b22f6255c1278741070e1c543898e1d1c421e5c70c4a7f801e24d401e803b0b2201c404e8d6f041630448e2854102aa03e41748c1910aa216c8bd895710524b4c9988ced0e2a2eac53f4c19810a012465a4c11841a240c8ac885d12a2021404493310092012c0ec8715195e33841ea9246971305cc1274a7f9b36368c6cf87978eae1e5c38291f4926b083408d812f024a480c65f48a19016003c49a811b025e049445049359016003c423830f013a24d40428089009a012c0ec95991a3924d60d5880b007a00ec01f8847061e027442d8957126a29fc026956894ff216c4ab885522b202746b78dad1b5233c43ab872d17564cc46e187150e0a371c3cb86e4926b36446c288e38dda5132405c847061e06ac04e8d6f041e0844ae0880b0a8215ac53f88e31822021442a9159171247146d683270036019c49a4c11841e0844023801a91c706ac423880b14fe0c3cae0809d1822238a53fcd6f0416084408d812f01e629fc8a68b88982335bc2b58541013a215442d915912ae4714a318dac90170c3cae0884703560274105821101f6481c174811b101620a4455885b11c702140268d4c9017481c08d8d6f0422082c07d83172b8202746c48d85009a1c64042885b12ae0c9c998880a908f0c3c0d580711ade082c108801d004a008c01088e32b82161c2b580fb062e3614193880baab224d22c3cd9119f61c2462b831704d60e4c16e430f835635bc18785871016007401280230042211c607c56b1ab9211e105821101f60c5c6c88ced0e0e17b426c480b813a35bc1058211181e3044405811b01ea2bec0798c1f05d20c5c48188471fd9202e6088c0f013a35bc60c804f010a21548ac880b183f150468d8c2490170274027808510aa45ec8ac8d6f0182082c10880fb05d20c5c414880b1fda564c6c84c19813a35bc10582111c4e159457d813d01f6332c17483170092364c04288a510513046607809d025e304442a95b4982304bc060809d1ade19b410586630cb619a4108915922f630446ae91c50a8203ec17483171052202c99c4c11825e02746b7866d0416198c32d866904221c1c2b584d901f617ac174831710524ce46cf804f0e2e1baca288084981f35bc3ab809d001e00fc01d803d1832303c2a080e31822456468d8e0b184a36440979422983300f401d800f013a0ba40708c1122f620a46a44c119822083c1068855120e0214043812303b2358438b84df0bee450c0e78cab03b632ba608c211041a013c024810f1995303e01e803b007e030404e820b041a03e408d8c0f10aa0214044804f009a012c0ec8e0b19fe364c6d88d2d0dda0eccaaf8df2981f02746b7917b181e33ec6c886ef049e1dec1c387051c39303e8ac809d0dda202c67f8d9307662eac6f987f91c69202e376809d0402013c38b808510a6216c8e5895709be312c404880b1075161e04e8d6f041608446ea804f0b0e238c042885510b645648bd895714fe2e2407d959724552e262a085650ad637648e28dd094ff02746b782e9062e20a46c448e3841608444714587809e35bc10582110236161c00e802501ea15ac6e84587823602746b7820b0422161c07a8afb01e615042b58dd905d20c5c6e891c51b12240c423c8471051161e08d87171832030404e8201041600fc01e95971ba236242c380f905d220a445188ab239645f426f84c10a661a5c2cb94008b0f00fc6e88717013a35bc2b28dd90bd24cc2187c1ab1ade0c3c08d85871baa378c0278b89003a29fa5c4cde315f6562a53fc7171832030404e8d6f0402082c01f803d1ba236242bd8dd90aca03e41748829114622ac8e5917d09be16142c094008b0f046c6b7866d0cc6196c3348123025e161c53f91831c862bec007914294ff1c5c04e8d6f041629fc612920701f2007401f803d05d2364437793b094ff1c5c02780c1013a0804106802525a61bb44a8894f22b2472c26084df0a8216142c092072802003c9018c108b0f02746b7820b1c62389c2b28afb2b8e03e400e803d1c160ba46c992d3230220a2187c1ab013a083c105820d061e303c53f8e310e26161c96986ed12a2255c8ac885b0986021404485d3008e012c0ec8d2d039a0f246f981e124ee33fa2c3c09d1ade083c1088e0b007e006c2c38047284129fe060809d1ade08041058211009e1c5c042885510a6216c8ac917b2396255c26f8b89183e314c6258e1914fe15ac41482e901f5312e34b87170dda4f5462584c098a7307c34b871701820274100803f007a38646cd86ed27da4f54625c53327f12e2604e8d6f0b1215ec9699423189600fc01e8b88989730941058211126a) (q (ReplayFast.packedGroup 6 0x1ab424c88248ca314cc33c8650981f06f424a83d69713019490a45e580861794a644b638d12089a5aec0c704312bf634f8825104211e43c18b9104652bee24c933c95f311ec1a082e1093e10e41d48332955b017c15b80a893c700dc161959e8acf00f418b826a886315642b3866e877f4c6c95943bd877e10c41de49c1a44a08fa4cec0230dde262a4cbc5132b8923468ac917b11a125a60219380908f149496247ed80be0afc4b4479780621bec261465b80ba05740f581d28b0f1cb43c443b3870e093a100c2c1073d06ae1d69310813b018c08c40978df600c41d9408f8f2e023c03095d48127029c05481fd05ad023e0d58c37108e023c6b08d670afa1fb465a408f908e017c02d8997011e36c41938cca811f016c65a809d01260804423899700be196c6b7820b042208344f191c31382023c04b8127251a03cc07a899d1c1e0ba42a08fed0dda161a4f1c4f51a0d27068e1808f2249265e02d9588908f196c6b7884700a227044cb8d529383016c65a499780be33d2100c2011ad5024e10087970a4614a432d80931c5638f44cb857d0fda334a4cbc05b2ba5196e007803300a1024e32d89970125267610582111339024e04e8d6f04160844049899d862e03ca049c051012e024a32dc09d0cb6014404b80910127024c4ed465b89da02746b7820b0cc619a4108899701e603d417485410ee6550402d805d0cb6574430d87470dde161c4e08e0a8b0f00c42c34997812255021d9cbab070e4ed2100c201035614b461b42019ade1bf40d584410892113c100872900ee1d443fa82bf057a1fec1ce8c4318c230ec6338c47095a0e0c24e8b84840335bc331844904021d5c39187eb0ff656ba100c1ab076608043cb805b2aa524d636f87788cb7267433686630cb619a47218e310afa460a423c14715f51e5e0d58c368b0700c437d824c8767310c6ea8de3076637546f1805b2b190806aa693892a9a554a0d5cd6f0402211c49a81ab0b061ca42768d530dfa01c4220844900ee1d4415e87fb095a55040328797012e47e4aba479789da4a34ad645839ade06ac3cb8d6f0402211c49a89971aa6160c19493db09ee36c24cec20d022a399c57e85891c4d160e6b78201108e24d40d585832b59265e71884f309ee3864ac98e42908f24d44238d60926b0804108820f003606ac6b782012b82354c03395530e4e4782423c1ab108e007c0108935290649e463749359ade06ac4238023004a24d46c88521251924d66b78201108e00941058211062e303c07d4847809e08040d5809d1ade082c108893513c6211c2c1856515f604f407d811b05d20c5c4ce95bd132d211e4f184db1aa608044238af9041e08445b14a7f8566315a4f1cd6f26f606aa4e0caad1c1d24d66b781ab26f624d40d589c10cda198c32d866913c6460c2be85271c85278e2bd85890a4e333a4e0c20d022a01c42938156926b01446a981ab00e235bc3cb89c1126a136c04b820d02a2449457e49c19ade06ac3cb809d012e354c10086fd0b062704aa98729009e021403b899d10aa45ec26d8751057a4cbc9f587f528592706028893580ca211e6b983291a991e5e37e87570e461b943c486630892113c334953e8b0f13048a6824c8b071474acd42018402354a1d9d54d2b1908060078051007a00ec01f801d035602746b78201108e1ca42c185870f2e09f415e83b3009e35dc49a8997114226724cbd5b31c3124d60078051007634342c48caa91430c3c0f0925111550ece7058cff1b26332c6f986fb02460eca3cbc00f00a2450c07080e30efa35ba2c3c00f00a200fc27687970aca161c3be45838356003c0288d6f0dfa160a423c8470402003c0288d6f03561bf42c1800f1b6236fcaa695ba908f09b4100800f00a235bc0d586fd00e2211c45085838eae160a450c00f2a9a2bf4136832916ba4f6a423c00f00a200f42b285272ace56c22c3c0e10b0d1e5e3cb84f309fa389a3cbce0b09ee383a2c3c5650b69160e3bb80ef0ef1080610081aa881b1bec1d9430f8df64f3a17fc2ff133e05c44d842ff82ea05cc4cb4201801e49f20d9c8a310fe06ca0d5c0711ade06ac10084ed251a37ec6b584f909fe328470582ff001e2704a1c42ff9ade570457d8dad027a553a100cd6b035601c46b7820b04220c3c3cb8201003a009401180212b8230942c380fb108e30ca100c30f13c606ac1878797081a080404e82ff2b8200fc01d803d1ba224d408d81232286331a17fc1ab061e1e5c2068201013a35bc17f884727b50bfe2c182fe908f1c1ca0242ffaaa63742100cd6f184a030404e820104160844007804700da019c07d920711420c5c08d8f531b22021460e8dad05fe331a206c797061e06ac04e8d6f041608442068847001e011c03388a10aca2bec07d811b05d20c5cade8c271b1122866908dd8908f0c3c4f1840d096e1e5c0d5809d108e36946f1954d1bed211e2c195529017048c042458380e203fc8a18583023604f43898db5009a5032206c797061e06ac03695c10076103408d8d530246202c8a18caa9017228408d95c1007a1cd403686ed013a048c2c188470e2625444ab933322f6216c53f80872286202a450c06d2a9a55dc6ec8123199d10360d5830f2b8200f401d806d0f2e02746b7840d19da340c2b2954d19560124ade82e90ef9103604e830f2b8206ac01d803d0dda) (ReplayFast.packedGroup 6 0x1c243bc481d8f7a20720e3c1c70386006a6eec80f1bb954fe01d803d074154e67518e9705163a52a99c499229954c60078112a83f02eca0f5169833e45a26dfcdbf014d547e22f84a4aa2b226ca87c88703c953ae657847304161a249ca89310f02384c6b0512b8f4a05a489547d5892a1f520d7d4cf035e0e6aa71c49729c5533e1cd870d073d531e03581d2a67b125499e4d9b86da366aa62c7b91005445e34e91169d830b5c16f805f0501383e707845882633b0409854b9806a06520e6c063039952ae17082faa93f20c499b53d589264f52a4ec697122e249c2c6864d0c0952662a38cbea9131a142b654838d56072c121484d909a264aa39c2a1210d490692083da9d5f3af475782a11d894ed69da8e9b1ff60a5c81053e78e464f9aa28c59728a151be89884a2a8d716fc25ac69b096951460828132a0eb19eca285069a406003c9044eb19d6241d4a5c8ed09d633ac414b82a320d1246e34e891aa8d3121409a546392ba254aa2ac67b08c251460b882169d633ac41458ebaa89312442575443888a12baa1fc2a505520a3c8464ebf851a3afaa11d42311353d567aa83b11e611f262e587c90f6238c2a1cc4f11dd150b61b683d6a847221c0f34dbf80ba36faa10c23f00c64442a0ac0a5280a00d411054139ff23d041989014a81b486411d540580660292a00d3f918920a9c62c53f9988a373c1558ddea7db373c6d3829318894f9e3929188a7bf113418c53dd8066029a98cd3191d8d4f6e7048e5f055631a2920c7332481043e008810ea7b3016c90c53d5906212ba9e7c5d10cdd495634d848d18a606b492a53b9a7720a7c1498fe2a7733a5c1438e94a76b4ed414a82931d454ed680182ab1d2d4ec61c68458a757233c44553a9a1223b1c14f9070a72f11c412f818d07354e461b687d107b11d3e3a782da8fbf1f7c9c7c05d03a54e26034928aa70352fc9738822a6d3004c0e9536380be09fa9abc353015d4d4602f938ea67f00d41d0533d838e531a99cc8cf11094cde3e88c108fab1f540e583daa65f06941dd531b833e08fa98cceb905163bfa987c333086e0ee28fdd1fb0f59392e35684991c951f7e1b7815d07351dc61b7839c8edf1f7c8c446cd8ee21b343b75305885a127a3d9c7b304b60e82899c10322654ade2238320a5331e0c3dc8da8a5031a74a4f5277a216496a6d2cda513294996476910b1b69496e23f8db4a4ab44241185251833e0f6a916c653299d19c6338912685cb20441728458a44f11c413087b3073948560dd9318a40f016c05447dd81e21f728fcc49901fe4da28f1c2610f660e82899d1331139470e2448232a37b097c0c483a09b4704042448da2a30709bc7fd516981fe2bea8a6d111016e37528a1c06904f944e6356911e9e7b05f40c6801a9e0744c42524e67a21a129272dc5d92665395ea95823e9ca714f46ea4e4ba2d201949b44e47a21646ca721c6d9253138f6226843f073938e60bd801a9c6b08fc89681d29c630dc43d14845908a2eaa715c02103c20aac4c54e27873a0e7c020826691bb0dc43d888dc9c431f9c6d44e1d86de006a70cd1b3091253aa3eec68904511f663ee87d89c2705f400d4e0f8a7614f41734df3894e37cc1134e0b807a4eea6fdc065250137de032827e9be700ec07b4def844e129c01d92169bd346f4786900f02423d026f1c12b1e1937761b88458845b06b41164d859b0a0e8a6ecc95d114d375611f911100c6044a6e8d10d093d0e2e238838b27b1373601f84d89b8f00640e94dc38b6e413a6dfc05b15f536e602f82789b6b040c34f82329b633044ae880fc9b5b0e2c22c4da98d5a12648c447d98fb21b92630c68718c11d8617287609b4b23d42514da38d3608ca6cfc8f50949366e24a84589b2700f49d44caf88e632ba6c8c1ad0d3608c26c4c3f70851361622683209aef0e341904d6b86da3cf26b0c473094d041e02a81069a9b0a6c8f14d43807651ca69fc02d288534ee15793de915b201c4564d358e325522698c6912a2934b6014956c9a530a74a374d2580d251aa690c73527cd347637d93b89a1b13d49c84d078e2e4f52681c4fb256d261e02689868f0300443c04c5d8f6a3172623c70b188d30662488c1899ff1a3c8944cfb8e264dca67ac6eb2b290ece37c83b299e30d24a9c4ced8d3a547a117c69b045d3396010957c99c31194a4e4cdd803e51a266cc4712955334e0169448999f0a74a0a4ccb8546508a663c029266d23a601f926490c7081c431415b840e056a404c80911d11e56404879490bf081c42f48618412218205ac209016925360ee894c98d7119c6354c53890e314a661c0652509265e0308996997f00c49f64cbb8572515265cc06b2b312eae0178baa996b11d4a444caf8d0e3c0a655c04326ad329616093dc994301aca094c9d80ae495264bc49125e524c61058930992711bc11245678e12159a4b4c70b12d1323e02293aa99170b2c99f4c838a4a4d4263fc06d245931ce022922698df1244a904c6b8cfa54c2633c67d25c254c2630c4a7044e02dc0c74c5d86da06446984c538d325262625c6a5092e2092623c4d10d12543a5aec67d16b9310e41686930d6930ee07294f2830f039c0c34c33834a43e2613c7d107b530963479138896b12d41184c1f87d610a209ac2331d8204d260ec69b034e08c2215c42b093d30661ab84b09823))))) (q (q (q (ReplayFast.packedGroup 6 0x1184b21422d890a08b2a96c1452abd51c62379448a503122c9404c5d88e631721d9c02d076530662368c188b9f1194a96437786ee173a175c05905d5519e14b946695f3231457c535d852e51c2457c059115d2246031935c890f121c44854b188ea52c2588c19f16214e36031938ca64b1d2c992488380b2220a633c46718cd53d603594f4a15f1a4c85786b4ac8f184cb1c5645873a4d0c1cd564388ce2d6a84cc6410c5a13a2844c015001e03ea0dcc17b03713afe75f9089051e3b5275fc2a51d7d420e765908305264262a44c5ed291159062f5839eac7f0404b00563d88fe3072b1dc0692445470e08091c2ac7301ac27440f3802a003c0795637a0ee1adab1ac7350dc9373628089d48f5715ac6e641278f56049c73c812f1e9136166c284d2a97b11848d7548d8db213a2858d48d132542bea5e893ca13b11148885085a13a3b3c84290b1128a42bab19c44508760e72b18c04d224158be00c801301ed58b62a68f14a80305840ca4dad9d6236b46ef8c45052e369a9fcc48111591726a0093f8817702ec22c41818b920602b15c07b03cd404674c9011052e3fe26cdc20d1b3558a6a07830b0ae15006a0082a5055237f2b13cf3d094d3aee75e8ebaac4b37643b5562388c20862b10c7090efd54fea9f9216837317340dc5613ac264112792c2f305e23c92b0fd01f208a0aac750561d8dfe1c0c1ce561b8e02135a5e8c67317a150fe12c804307413b16886951e940b27a41a08a049b0b01146c24de3825a378a75ed43f1d8a0a441538ebc9d8b50fc762828d1db558662398e1d1e7a0e7a1b7c0e3003506061b78180a5131c2494441b986de06e2b0bc47f0949049e3d58123024e3a82b0ac6770cea2abab09cea109fe40aab08d611068e0d144fd561193aa0d2458b560f9b521264963823eac1b19dc559c673156538e601d8e38aa171c1c2684dcd8e0e3732994c46108be2a32780cf0126523c5408e8ea0a65304840928e74a10f018401b80a8a0ef225c1184f019e923c040958e788f573d043d5900ea0db1a54a8582309b5b0e3c6d6506b901a0db49944ed18d1e1ad275bc05503553abe75b906b1da20a2c1518eaea0d73adc15582951d5d3b46759829720d53ade75b8ed1050e0a7c7574ed1a11a0a2476d4eb7a0ee41b41498eb69b0b11c401f80431b0904b60968f1502523a82096c12d025e39d26f1d00f1bc63a6275dced12102421c1558eba9da3583476882951d91583614b8293213d50b603180652859277e33a8aea939f273c4ef55fb9c3a116257bc32b064e40124efc9df2bf62bda4e7c349139d2d8e0738b62ac171a5423f96098d6e225c1195607816e00cc07b5605803e04a4a305603a74608cab00c4892ab557fe38d923cabfb11f4a8f8acaabf70cfc1a189d2abf319d43398beeabef19540b3550d8d2a11fca8655f587ee0fb44e84dc7802a371a4e7c341068a273a4efc347067e277aaf9c687196957c600b800f033544c663591312a3d57be19f82e1066957ae64794e5246615c2af0d5e126f922f61b395d4871322f41c4559788de565a450c025114157a63438226821f016c08780a6abcf018c0e755e598e609ac384856c87a30f4422c41cda3b607323d9c41b0f65578e07581830441530624c93372a0a074a1e8c3d12981561623d9584abc33044237944909321ab411f83cd28424dac07e820b101a530422c941f06060884a8281ecaa630044a9841f183e208fa7c5c011001e04427bfc03701493df67bf8f8b05163df27a8c1031ea153060b1879ea8cb0ea4a32479f8f3e0de2a4bc367090a53029abc4650cf6525a20fc41f26ad577634481832bb9252e4a58c529caf1aac72b47dd88ea1f72a56c491295906c624381b0826b040409a55df88da162a8c1c3e723053f860ee8fe0ab4b123cad255dd81da088aaecc54717c5474639891d09ca7197c72955d78b4204daaeac2e108c621ca9bec46f26f94cbe1b383e9265d574e29492a2ab8f1e3439b55c38c5616eaae0c48f080e12baadfc3f31ed5563612a958cab770f946e855b98a765742ac2c3e52b0956de26e90eaab6b1c243bb55b38032005c08951898fa24622ad7c53b0cdd56b6a9795d0a9ab0fa41dd48c188da0d4ca6a464b8672231c460864b10e556360778318a9ab124c418958ca41b0dd41ec4da5890236922e7c5cf0f450f06243920d078120762dc904e836b123ca6a41b18d322072004c1b5001206c2ad4c3f328de3382ad3d4630ed9569620584aca96b1244a5a55a18a66165c2c6559b84aa03bc18e5599881e0f62117c103045d1dbe24b876eab2f101c25655958e4e1b92ac7c43d07b5520e24a9482ab1b1084256558b892e1f44a87c83110494906a87888e981f101c057448daa4a06f49208c0e886712346da433b8e0609a219bc33b08660cdaac4c7030639561647b88f191e2127aabec4650cf605d410b557588f6128a6c8c4851b214eb602293aca98306b434d83bb298208c2ab8c05b022555b6009801701494f1e01e93c68f5f01048dd47ab824a3a62367c7af0d9e1eaa100c20107454da6ab3936901ed55a60078194aa9346ecaa45567802a003c07b555f80662ab2aacc4732ab15576aa48037073555660c281af29e53b1e14a8ec6aaaf11ec24f55538e061bfc1d0554f910e226a6d2cda510355536a6083b8aa930e6ca678266aa87) (q (ReplayFast.packedGroup 6 0x5ac469580452d72339c66e8c75016e0c2c2b180f699cf07842f68ce6ad73146ca0756b189f21bb401284c3098216fcb56d1290cf224a2b55c4ed0fa60a0c62c8c3509e248f46268c312d3f17b4a07569d986a34dc69e84f92331591e3e982dd0e961f4c16e932d8e062dfe408880f0dc92a666328e3b09e6388a441cc411b6613cc6d747d385060ac416182c72c8e5aac3e9888309da0f7c54c96a7281e49642f68b7f1bea36ccb4e8d2e96ff0f7c54c85ed24b213d4b56844308a20e7c39596a108961f9c31c84ad0e7e253c3c78b7f17775ac46e74b7f96fe369c68f8cf31b8a372c0ee8385093a29325bfc9331a460ca469e4a99ad422a642788d2b1b5e37c4482878f129e1f9448f873e95335a845dd48838fa65aacb2384ed058e0ac41418b7f2d42220c54c8bbb9bea36cc6978e0d265a24125bec4ab106d2a662788d5e91071984333861b006e110c228870f281e135492c85d30bda0e7c13587dd1106381c6e48d4512e7344c4a68e6e9107110c228839f2d42112c1eb89731b56349c6fa8cf91c0a0edc2ff815911062df40b78a9892e725cc68f8db319e637141d885ff070a2df24b9c3af177635046738d2f0dd60e143c9897324f52eee5dd85ff2d3b38dc4a68d0097770ebc5dd4b7f8fa65aacb2382c705620a0c5bf969c99571c3c655569d9ad2356c6c08d191a9e13ec38a89051abe1e3c92c894f1af21bac39f4b7f8fa60b0c158866108962dfc11f81152d394cb63c786ed26592dfe030845108960b1c3e9964709da0b0c165803708aa19ac2218659101a199c04f8141028e12ac11380bf0036059c9a086210c4e065c1cc883710051f4eb2384ed2d6e0b0c15882c72c8e5aac14184ed006e1f4cb4f940f254a18542f68b7ead3f357c2788d648fa713b401b844b08a21f4c1ec865b03e64a940e88b7f2d3e5aceb5984f509f63832b59ce2909e23842b4fc661089605048884b7fad4213b401b845508861144387940f09aa49642e9839f04d603a418f876302d62dfc27a8e4d2d5a5a7cb578db71a0a39241d7879304e20e144b94b7f888611441cf844b07b237d46d98e3b1a0238dc1d7838516fd1f4e2768037254a1f4c6eb8db32d661cacb5ac3291c655aceb538e0d09f638a40a0832719991f4eb5084ed101e203427884f50fa65a9c3f08daf074e1f9493d96ad12b11f4e3e9872b0db200dc952811b08aa110c228865b0fce1f941cf826b05d25ab4b598dd31bb605ac98e831ead675a8439f895311920d44b58849d1b055ac66d583291c055ab637486eb123e39240b58e62ad570b2c6b65647858e0b0c15882cb05065aac3c796ad1bfa36ec6ef96b11a6e5acc71685172d4a591ab59d6ad05960a0cb55878f056236ec1618ddf2396203402c927b23fa0ca41d396bb0bee183c72a56b19022203494a83290e221e4472a56adad56472c3c782c705860ac4141844b08a25ab4b5883d72d720c9cb598d2719665ad46a283af24f634bc194851728b634f2b5ac80d07be34bc8fe83290bee183c69e56b38e322044406929524ae0ca470196a91c0d5ac614182b10e8a25448ac96b10e221c64b5a96a0ad630a0c15882c3058e5aacb56878f101e2034b5896b904e20e9cb5d96b32d7b1cc430c87e0ad67472c141878f065209c41d3880f101a5acc3f0872b1ae95ace408880d0bee137cb5956bb858e356c14196ab0f1e47fc6c056b98562353ab5bc61327a15ad6228844b05620b1c1ef83d91022203cb5386e51b5e1c346e28bab19e6184c32d56b3ad5238cab58c2b12796359402c8d4ead5f36dc02c8e28ad5b1e3c6d38dcf120a348cb568deb075e49ec6eb93cb8a2e4f2ab56c78f1b9e2414691878f101a0f7c30a81f31bae49ec1d3860f1bca16242bd8cc11bb6050444856ab85960a0c4a787451ad95aa63958790ad4f2044407870f0dc95a966dd872d06523952b51c98126b6398ab50c7170e3236cab4fcdff02d637e2b4ecd4f1aae0c9c65b569b9c5a38542798c58923f1bb43758e1e8b4f151c379891f0b4d5a66179824cad2f017c01b82b101515a568d0866ead271b04a0349c187922702b48cdc71ba955ee376957aad1f11bc110568d870a2112b45c75505f21db2b44c39324653f8ea9c82a3052e3f8ab43c171248241d2b42c47f0d2a46bab41c1030b3a582ab40d1551849543e249950eacff1a9c248823eacfb06948da83e92a2959ee01286f30985473637d91cc84a300b437c8250acf314a4ae253c7872a4f1ab3bc47105ca1e2a94ec05d006a4a72452c8a527d559d6227844907ad59ce08d85b491b3236493d51c9a39202029d4c7ad0daa1db275cd3a905260a1c75c567181ce15c2b37c05b014d59b60a185b8a59f007c14792ceacd70b14b32556f804655bab34c30b191d599e026828f010959961858e0aa57f14ac95f51fd8e4247f2ab0c54d0056558495a50c59fda4314b31c3871f113f9e7f38ffb05123a6a4b7c96f0d9d3c0e78190faacc30a1c761565fa89202bc236835eacbb5974504859f141959762d285a317c547368e684c4aad3005cab45659acb22c92b2dc46b2c6612bab2cca3700f6276ab2bc4911cad59560d2848520d9594e47d8230aca3338447d8c1ca94b0db420194a4ac9f1c9c271564daa4e26cab25c677137559260848b90ac8701949d75391880a4e424cec2a313391e061058780aabf) (ReplayFast.packedGroup 6 0x1bb493f85d314ca216c4ab8743289a1b4c6e294032d1a33ca532c283000a356c68992ef09fe50bc53295071b8a2eac679550789fe1bb4407880d009a4c4460a83a703c25af4680542f8dda13fc93f85d3050600146ad8d1325de0574a01804d262230541d381d91aca184ca63540382ba0104408866b08ae198432c8db31b924b1c8e8864104b60662977c4ff0dda112c22887b90e2a0f643a18951129e45643c792831b6637140358bab19e6184ca3c4d1389fe1bb401282831022203c3868d130e2a1d0c4a8894f12ae45643c7885b24fe130494185d30a821edc12c825307321dfc6798dbd03c20cb404380891902012408d92171979344e38684ff0dda2044335880f08ae198432c8d130dca4744388874312a2255c8ac885b24fe29942e983990f6d344e3f28e3a94cb3724689804d03c2305249dc8110cd6115c33086591c46474470648afa5de0d82100c93b2806356c14182012442136cb5387390e6e37043f28dc50dd615ec6db851b27fa503c64085ed003e50bc6794201a80624ecb5387d30e720b746ad80052a0e1cac30a87e52d4e1c44141844308a222bc1008c73061a0c2c1aa8d11286255cc0ec857b14c955ce27c804f010e216c4ab935b1a6a398aa18c01f004231c2688ce692862343a532c4f90b1229949ad894f12ae224442d8cad18da078466e4a659c92344428d81e114c922be27c96a70e2205740f785ed281e146cab98e451c9216243758cd100c622baab9c4f92ae6253c9ad857b1cd155ce3c7927b0afa0e9c2bd81d300c6336aa83c93b09b65a9c39c941d901a571aa01c93b0fa61ce416e8d5b18820164a0185eb281e13b43f2912118c9500eb5387d30886114463186eb2806503c2f68c3104020e145cb540380b213b428d897918aa31942bd872b18bd17ce02285f292775a9c38787d31ab6204433584570cc2112c32c880d08a224ec6208c5123a21cb41ec8c6518be0ebc3c38bbe92771f4c39c82dd280624ec4b98e2e9277500c6ad87d30e720b74330870f0cb22044335845723a2110c2288cab0a12503c2f5820118e60c346de893b20b5500e00288b30dd20a0c6ad96a70e2236cc7458e3b280625444ad96a70e5638cc3aa87690a82560aa01d6a70e22492a745c959250524ee685893b1cc522ce03586130a121392440c01f02560212002c7d30506203c225880d08a20f5cb2382c5000a31246d58dfd1a4e1c644408e0711663a2c6f893312612220c6fa53098e3201344a789570f1e472c42d927b09be06a460a4e8b8fa631241628dfd11661c640268283102219ac22b86610cb21c3cb5391d10e5637d47018e8b129e255c3c791cb10b649ec26f81a90af633746fc93fd19113a2e3e98c49058a37f4459828312ce1f9470249678e324d6a459c4ff09f237c46fa87312d4d22063e98005189236ac0268d272c8e0b146fe82830886114492b88b50f1e216c4a78881116613b427f84f91be237d46558c732c82503a459ccf51c0a30bc67c802128052206b2382c5000a37f46d582831a4e495c3c7894f0e320c349258dfe865b007c3749572801315342604005ac8e0b143e982831022203c00287b91d1650746dd8d37009a0ebc38f928303be22cc45a888110b65ac470a8025010e13b4b4d896706f64c24196825700121b92196d50704d6396436c832d12894c2600780411a124c2491e56b185060b146dd9283116a216c459888103be0ebc3dc96a7001231cc1bd896680130b146dd804d0506203418583551932007c66e808109da047466a95c7022a019c11584e50bee0022a0ed647000a3a2c228844b07ae25ccb588d1f1b7a0ec40ef86e9283a296427684ff1b5e5aee31c940ead631c54745828325061e3c4a7924b2d5725cc6b8569d9b6e36bc6d98d8d1b795076a0e9453809a25e2a0ecd1f0762077c5d6864114b125ce4088972a6bf20442c3c80d0b0d3a2e16287d318b2310461a828324ae1e3c4a780550e321f4c890873f09da1bb43758c4d18c6339e2f5940e92e70c34aa14005ac8e0b14228844b07ae1f4c141880f101a00144b9888318c925ce407880d12e63724441c731110525ce0268a990e221cc472e8d45120a077c45a878f10b6253c60a8e2319ce13b4a0785ed0bd625ca60ac4ff28392a660268811101e2034b5386e50dce2a6460a88830356351260ac80f101a305254cc80f101a2a6460ac8831cb92a66407880d09fe388c441c6110fc10016b2382c508a2112c1eb87d30506203c4068c152d4e001454c88832d361f84b5085f71d1613e427f8e0c9d171f4cb558c50800b3a2cb4e800518b231049af8c4c800b5a740029452ad3b203c4068d371a8a34bc69596a10fc217dc26f92612af500161d681df000a24cc4828e2c800b203c40688b3116a220442d8005010e17dc01287e11c45514e6dd8d1f1b6636bc0ef8e6f8dda514a60ac7d31d16591c16282830e2230546dd8c411a3e36cc6e484f90e563704737885b12ae4d6c3f28dc49cdf077c27c8cdd010e32040128daf0af64ff46db4c158e221f4c7459647058a0a0c60a872b1cba31946a28e3b09f224140ef88b50f1e216c4a78ce799ba021c9ad8ca7004239bc1858c2f1a2530563e99647058a114422583d7050620145de83ad186a305469b8d2f1a7a13e42c48cb32d3a25444a7895722b2472c42d91fd0d2e15ec2c08d330286))) (q (ReplayFast.packedGroup 6 0x84430819f0bde02240ec81d30bba05749fe8d048bdf046c09185ef18f24ff40f78d0490c321846538c9d18e921864308c9d27fa3932442c087010a07640f081df023604a409185dd0bde21869fe8d328bdf371c0e9811302ba32b22eecc71231e31d22a9c001016a2044407870f23ea011415782ad1b9e380c2bd8df927fa564c64496051bfd02d627c804f00020abc15682830aa602d46e78df11c0a17bc12c82532af60e66012895112ae456442d8d1b010a150408d81290246322490b8cc4816b154c27c87170506201405a80250732308473781e10bb90e663768025050617bc1cc88099316009427c8717100a078460985ddaaf625444a7915923960eec68d95a30cf216fc2ee85330d2e4f222f7c70d101e1edc2e98567aaf60bbe8a283ba816b154c70f80b503b207840ef8cfd1a5617bc8b740b58aa6387c00082ad1ba613e438b804f050602d4485890910ba255c0438cdd130200846468e1719fa0e642b340b58aa6387c3868001055a374c27c8717009e0a0c4048d2b10c2323405a895710b6021c0108cfd07320bba05ac811130202d470b486189f2203c00f812919ba518442d8e1712ae4664ace8e1a90bf203c406873307aa1f82404cc9d0fca388a2a9cd5f05060004157880909f21c5c02780250776346c2ea92cd129e255c8e5885b2b46305404285e91ab600041568d5703be04a40918c170a661a5c33c86eb100a239447088771092243c48c91290aa6568441ec7930eaa20ea404c6eb09f24b2a000c0011a9d1dae3f78dc88a6f19843878659102219ac22b91d11b92140409787f90a1232ac6e28cf319ea00844ab885b19ca021468f80470a6d000600085c38fa630e229bc61309c914d62788baa816b0c5caa14001901202d43c7894f000213e440482830e8911a639f944b02b50eee37684ff24fd000605a878f129e22d442d88090e32000416082830ff20eec39f804d0dd21bac0ad8de71c6e398c28092cf0a124a3465143bb80021fe405a878f129e202438c83ba88730c5c3bf43bb923e170a05ac80900020b0405a84ed0a0213fc27c841b077507b66ed8327065207b21ddc3bb1ba60c946ed43bb864e0ca40f683251c1a0dae9af8e1a864b068c63941ed9c8a38a4a2d8cd08347011422a844314c9056e37486eb1cc639246c68e36816b202400082c10506355c05a81a302b625ea0d1c0251a1d02d64048c0d1a26056c05a8d7882b701341418001058220246068d5712ae216c967894f23960ca4193871904e20e9c70d8cc9191a02dc0ad92571a56018c9af8e0d23fa044c2fb811b03da02140108cfc82b7386c408880d2d52388a05ac04d050600041608809181a355c689895710b64b3c4a8915912b6255448f8325064e1c64138848307c620140128d1b24fe2eac2eb85d5182a599c103812f06920d0c05a86d706d61e4c3d3876b02b614dc41e81a310be15da0adc8610aa610e448a8469112a085205ac28300020b044048c0d1aae344c4ab885b004a25448ac804d182a247c93f85d51756346c967896d064a0c9c38c827107c61b5429a886111aa1ea41b383bb24ae079444280b502b620f21ddc809050600041608d5707c61c6402682710906255c42d8c15004a599c1b3834908964cbc1dd819f0352108456f946d17ad2186444886103ca068c41e4d13923e0a0ca264d0f8dda203c1ca870d0f6e174c26191452899303600082c11aae202438c800105920a0c1948c0d244239140978d13072a0e4c7348d0f0dd6008489fc7412592599a689c04d06520c9c66d870f0e3209c4408866b08ae198432c913f1cda47447199361259e022464f85671cc234d44a791cb23fa06a469e80631a2544fe0268329064e336cb5387b924ae1cdc69e80671a26327c9b092ce9a2701342b380b71cc2462c69a815d12ae343c42d8021010930360268329181a255c42d92cf24424ff464f4c0d86525a9c022880900020b2469a8c0d0e56564c7304c0d9a6a0ca4b538d130e5a3032689d6a70e6e36347304c0da83a5a9a532d3fd2b260c7a421c7ef1cb9202600082c91ad90826b53872d1caa0ca46ef4001841200046b6460f83b2486a1d4d26923f90826381874b16fd08063f58c64800b204440795948003356c00287d305061ce416e82010412310462687190dda0ea4628860f0002014c616873f0e3225448ac87d3101245dc62a48098fa60a0c68191c5185215043c2c03d0616194609d92168c1f1f4c1d48c510e320a0c407880d0c1e253c3c791ff04e231941d396bc8c1f1bb438c85c385061cfa1d4c7d3050655ec37684f100b225e46328719181a067c402880d12a2253c4ab91590f1e472c13884df074e0ea42fb86970c1e317c2c485810af61e146168c550dae018c94281430226170c61480b10056210c26184c10cf21944472886317562022104c2011ab600140cf8283100a299438b804f09f2357c01286ed2af625444a7895722b21e3c8e5927f0982137c33c85bf0a661a5c10388e5109218149418d4e840f081c104884294cb08043e9873905ba356c002828314ca36bc706804d1a264a0c3c7894f227e14048bb8e10a27f1c6489f89731c2d344e706880f101a388c49d86190e624b1c37387e109da4d9a532cd5b000a0a0c37684ff1a264bbc532915912a21d0ca2696a110823722532c283000a356c68992ef09fe) (q (ReplayFast.packedGroup 6 0x1154054825d0c2207f495888110886196422880bf0ade04fc1cc955d299e1ddc18f4611ab8a050405f425d800200dc27684510cce097400d439980021154221826304d21c2418f425da49e4ac40b3415b84ba357c276815b0732000401b80610156110c2288553a75a49642a9415b84ba0014276800102b638548bf940f041230fc39d8e510c221bc42f58e5884130014387885f041236ea39dc0010cd6196461f96690ae518460ad800504ba385438784ed2d4e1cb472a8d8d1ca21d5400086610cb22044335845723a23974a0785d30e224eb41bd85eb1cb21e4c0f6c7ad107625aa0adc25d09da14040ad81ed05520aac14b861124ba36ba308c4db0002204433584570cc219640228c8f0e1e4eb4b53917f281e0ba442f91d106f61cb42a085d31b4e5a746d58dc91b8250449498dc512be1e4c61545c380da55da0f6c4db0002204433584570cc219642e18c8f0e1e4eb4b53917f281e0ba442f91d106f61c4439685410ba618440f68e451cda17ac73487930f5a25ac3c7925722ee34f20f6d6a70e221cfc8bf85410002323c1748951129e256c3c7929309b6000439d8e41187e07b239dc6610cb2204433584570e1e47446c6905b24ae45dc69c4611ad3a37043aa95a72495170e0008e110b86387c39d8daf22ae01b463f83a725fe17dc3088e1b1c461c4c972473b8e32013439f894f0f1e09c41d3917704ae34ac1db8e228b87136c408880f0e1a1fe442f86e5127637c46d787111d15056e12e84db09da0004408866b08ae110c330844b0cb21144373873b0dd2217c8e8969d02b6247c49d8e170ff21fcc4b983d91be238942568dd3075e1274586415b80024eb4a0787b502b50e6612e800509da000462c8c4d275a503c1cc86eb0f6a318a1ccc25d189a1c3c42f8c412d4e1cb462f86610cb22044335845723a231940028c5909da503c2e996a70e2200049d6837b0bd6318c3c987ad12d625b441d89510eaa1cfc62d8291187e311212ec811101e096c27f839910be1b9439685c300ce0184616825d1881170e12d84ff0732217c27684fb0b86310440788110dca1cb462f86610cb219ac22b91d118ca315438886ed0002112c228917709ca30d41f085f7076e183c589829518921fe463187930f8625dc36b875512e6316a307cc5f18820ca462245c3901e2044372871110be000422a866b08a2199c01b90870156099c92792b103fa059c00d94d3017e04fc0a093411bb636dc6998d051bf217dc148923c8aa74ac40fe839e8733096c27f84ed064b1b641d293c100da01846208c2d26be09761988c5e8373000422a866b0886421c4cb80ab029602fc18f801b0372098a12dcd6d000b1c0c0024257901e203444140b5a2ae555463f4001800202d4276925d0c1d02d63078325016a096c2e18001055e0ab415982830e6a217c384825704ba154c3e98d6d11ca0e643a2895710b63464487c04b03be3052472cdcf1a46012c0ef8745259230523e9c11b0cd619643e98129024645c42b68c95242e33423e9d1711bb5154e000873504b6170c15782ad05660a0c2a98ddf1b9e376c8b887d28aa7000442f825d04ae01b439a83250b860abc14194470aa61f4c1cccd2700960e643a247d38e8a255c42d95911a3118668a28baa864b357c05ac25b016a0004387885f064a38a212dc5c3016a000415782ad05660a0c12d870d10be37d47168dd7025e1f4c70686190e891f4e000825b0e1a217c05a87d31c5e0acc71685c30506204447285410a921dfc18b8c9091cb1bb4012936d09811f4e00082b3016a096c386885f0b221f4c33586590ec623942b6852f2bb23832472c5c300020ab405a825b0e1a217c6eb812f056638b41578df505065a9c38889810c33255c42d9591011234bc0ec81e11a0217ac8b7425b8b86000415782ad05660a0c30c825b0c1e1cd442f96a70dce4584472874112a2255c8ac885b087237c46e98d2b025e5642472cddf1c2a34dc09780250a8e012cab248959cb2385472e8d090d971e4cb46460f816a359221cc02526f1096e05a800104b61c3c42f8d6484b71b2c30c85c300020abc156828308721c2412e825b1bfe385c6f08e632d4604bc4a8895722b2216c1dd8bab2b2202242e98d0b0c1e34e221cc6cb0c32170c05a80010506204442f8e371c1a4d6c0128d0312a232448ac91c50a8210e4717485f9022203cb1a46cb816a00041598811101e38b47288735112918662e180b500020abc15682b31022203c38896a70c321b2c44a8e508d970a0c00082b3055a0abc05a85c30e225a9c30c8811101e1c54365812f10be225638486e490bf37fc82d874512ae216cac885ef1a711b2e05a8001055a204433584570cc219646eb8deb1bc21c248e8461985061b2c6f88e151ba6383438a812f1c461d144ab885b2b2234ac30c885e8d971c4436580250a8e1304481915910ba25443a28dfd1bbe38b4097806d0112077ca238d36910b256c3b448618a8e2fd230ac80d0f1102d63e980b5187117be30a885e864b000415782ad0886114428d83248bbb1774a074325864a503a2eec5ed2c810c962f585ed073e0c9205ac0b50aa700041598d6c84ef204440692fa816b0a0c27c87450aa6000405a96a70e6609dc13a8811101e1c3c8fa82ad0506355c27c8717129e472cad185f712ae216c2ee857b1ae917760278885003e) (ReplayFast.packedGroup 6 0x110c225880d095e356c65988e51b0532ce1558295054e30e460b8d4e91cb075458b47a59826299461087a501360004401863f0c4e239448c8d5b02b6000461c891f85562c9a472c44b0886304c2578a650136056c0008cb31b06356c0ad8001198217bc4728ebb123e3112660c661089608fc68c8d57054e4d52659c0710b922c9a610cc211af132b638b802524fe243cad184c10b7e1a5c655c5332d5930860d78c209857013c01081e1010d30863f28d80982f14a4b4b814b1aad304e0d787ef1b01303601b839303ee55b40cc4be582b61cf2589d5611931247e24e8b168403160447041af82b620444068201035e2f946068e1b0fe61ffc48f92fb162530360d787ff17ca08040ad8d7504ee356c3768b111a9d2f965f281af04021ee404d84db02b60004330844b08a2199c72a87ff1bfa30344728d370c360f6c9744c0d9bfa1ee4225845118b209dc6dd8beb87b20a4c8e34be5835e08043dc809b0002112c22885290ffe2f9472a8c591bfa09dc6dd83d905260ebc58a4be584022f94408880d25f635d25f2c1af0fe6247c3ff820102b648847018b111b812c4e6d78df1162301644bc41af94ca080438e815b000220449108e1b0dda2c447308c570e121ddc0d78c9e96231bb438e815b0002112c39e8951129e45648e58c9d1a7a239462f95a3004a0cb439b85f70982327c6f28541007a052418585b706ca16d407b923301f218f4a6d83ff1b8d2b7e08d863b0a8216da472c0370a52493a39bc2a91679080604d82010db22994472871d0f72056c000880d0e6e247c401873d12a245644048adf1ce2389429a8d14901301049f8473789b6026c10086d914ca23943dc87830e6e1c740ad800110221e94a1e87f91622389468a8e090dda00bc39e8951129e45648e584c1193a15046a3877700d239942a68ca92cf24f6c4048c689623203456fc81518152396532815b0002203436387f3106e1ffc4728be70e3a247c39e894f0a522cf455f875516220aac56f8e0496231d5438e891f0e7a253c6318adf8f2620ea55fcdff0556316a532c09b1ad92396221844b11c9274624e8bde8403204440782010dc9260629481f91233052c056420181361c3438486e70e3a056c22186590402394470b8e630e7a25444a79159239614d464e85891a1634e466b804103de0574031801b016e326c01584c30ba6089c8dd420182b6080444ac62b17cd08063aa870d0dce1c743dc809b02b600041008e590f26246440a8e5f0ffe37f444a89810dae241a4c0c7b90896114464e85891a6e335403181ef02ba074c13e83d89233203460542018eaa1c74406873d129e472c64e858910761e4c6a08cdf00c608043dd8be9167e14a4631827d052e3712100cbe52b4614a463141af8a8200ac48084c08137149c04d81af12320804000815b0fd601dc592880d17d201c4504834727da37ac3fe88151b960a3c6f6491980021c0c9608d74840324642da41af80021c0c9608d750402050c0d787291301262e3c38be89303355c1948d4e8403000438192c112f5026e3818001040214ac960809b028225ee6ba8589196d026e00082010a56026a441cc5f0652310212ec4550886220a100c2010e06056c00087fb04b924ee3a486e484bb2034634852717d64b0440a8c5e835f0004a2b415b84ba056c00093ad09da503c93c891482b706bc0ad8d65187213cc6af4919800219ac32c89732cca15d22b6c0010cd619642b78c570ad9245622184510f6a573a12ec25d1ad9154e2a98d6491cb25cc25547d3a3b2315427c8e2884bb06bc12e855389f230e212ec15b1ac906be0ad84ed000211542218037035e154c19d8263275a09a4384825d1c5a5acc3e980ad1107051c0a5831e8fa7017c02e8d2f1b66016c666866108961144046888284bb00042a993ad006e0cec0d7805b00be09746af84f11bbe33541938dba84bb056c0008553275a00dc19d825d035e016c02e805f02961f4c2788d6c8fa713b4330844b08a238546d78cc91a5649d43e98df08c231cec8bf425dad6609722a9c15b035e154c02d880d0f1a18447148ccd0afe38ca308c80d0f1a184466888d98af6336a308c80d0f1a16242be8e448aa7056c276800108aa110c2a980ad028e052c6b2861109e2357c647816b063d18460ad81af00b6017c2a9800109da02b40a58d651022203c3088dbb197a1c0c37287230b123702308c811101e184466a8cc10e061b94391832919b518466b28811101e35b438186e50e4616246ba4553835e016c02f815b0aa633346d98611064e375a441c7d303fa37d23e9c24307c60a541d683d713a2040c55f4553835e07641bd805d00be154c278888307c6239446c844308a21f4c69548e5888611446d787d383f21f4a46cc3ad052a2362441c44308a207f40fc8df10fa749641cf45538aa618460d7808d09da0004221844b0b7253ec1b14553835e016c330805d00be056c00086670aa635b439287230c3610743088de50b123302308c6111a7a162465946118fa632f4662861119c51f4e3e9832b1b811f4e2c48e031cda184614685ff1621154e22581af011a0004408880f0dca1c0c1308ddf2276273a1ccce2d04bb38542778e3e835f13b400080370156110c2288553000213b401b80a904ba0064055844308a24ac40fe839929a606bc1314399800200dc27680ab0cd6)))) (q (q (ReplayFast.packedGroup 6 0xba462b8c9100561e4471686ed12e6375c0ad88e50a82346c47e915910d22544aa38ccd289e36cc148944c819b000462b8c9100561e4471689731bae056c408880d055204a406692d31c66239497d85411b66346c2b3c7c52ccd0336376800118ae3244015815b12a2255c8ac886710b6159c2618cdd010a0ba42e981d9000e012c0668d2f042605c43d78d008f2325cc6eb87091022203c3c88db30e521b923c8c811101a0ca45538e328eff5ad46d942079022203c00282071ca21c244b9885f0dca5a946ef4207ad56081a36ac5130296421a103c63d0daa217c384925d0a26081a36acd570522353a369c90f1a71159e0ad800129e2159c00e8d968d9b346c2a088e48c7b056c00086158a1e2c922b3c8112c4112f638a873c86471bb45d5884522b21b4c9b841f192020022048c091157d075640887230c29024691080908137016c01b80010cb204e490491271efd02462bd809b03aa15b40ad8811101e2394730854701223954381893b17c502460ea857b013615b44728e610a8e136c048815b00021ce45f1857d0a5e336c01b805b06461b6413381f1027e28347bf859d0c7a2fca0f8c05b0002115422186610896379418f82a70272480c70181f11efd0c8e39c809b09b6056c2b68be30a5e024400086610cce0c8c6f282a70522380c6e0919f25ee186c69e8e6d0bfe2fc2191c0910ace0c8c70182951b81075604d8e1103aa12f470a87030c33204440787688baf2044384830d0efd159e01b81fd128d12f604d8e1101220004330844b0af615f470d8cc9289e36bc14a8297052237c46268dd3006e251c09f81f1022912b63c88e1a812302446af42efa3961e3c93d91fd0f7a2d020eac57b1c35024604d856d02b60004408880f097a075438180910a8e24ec58f409183aa024404d80010fea05a432c86670bea39242ec8b3483ab12f4048802f02d2026c2b6815b0002196433381d50e1a17d41778717095a396c72444ada6f2451492942ef9c7e39642a385d91655075625e809b0ada00040ea85d71c7d075625e809b0ada00042eb84bd0de6026c0ad800103aa364c64a82ef0011075638b80910136056c00084430896203459293330bb239243fc87f30c7612b40ea8e4e897b026c2b68811097a56d472044bd813615b425e88e5100a394225ec091013615b425e815b1a1a55ec30c8b20897b056c00084430896203438687f90fe61fd425e8d0d0ace37fc64d8e651b261b546f0456782b6000440884430896203462b877f191232a418686d5190912f60ad80011022110c225880d1ca237f472f877f061a1b546ef42efa2b22544abd4091813615b40ad800101222afc1778549162d0bbe55f80010d9a024404d856d02b62c740008811101a0bbc40486d90e1215ec3c88e6085df0004a1e8b21097a2b4c2e982ef0c6a1e92177c2ef18b6159c72842ef82b6000462b8c2905de3262590c0011cc6315c6514ad38dda1bdc72c44bd8ba60004a1e804109b60cec0c58b2115a612f45988c570dee398a569d3f302b60004330844b101a1144333852d279a2ca49588a330fd6186c02d83db1646090c5878ad30f7a3512598c70302b6000425e8c571b26316c6f0804f004a49fc09795629643056c0008b1d8a8e2c5e31a8b1e85df0bbc966409181222afe04d8d68801300ac00448e5902256d236ac4ad093a075431d8b1681231b3404d856d0daa151c2a488e5012120163818811101e2012532c57b1cc1239600087031022203c25e8c57100b15ec73087698e461b9225ec70310221ddc64d44bb8af6327a048c5490a8e00040ad876901222c8425d84bd0f4a201464c8c29009e55ec4ab85e92889201600088e48f4b00040ad929d11ca322464c880518e902462a385490ed20004a1e80410136136c0ad852f03f21e9404891bb032a55b45328c891946326463a86f7100b015c0d5857b100a3204a278c9e94cb000462b81390afa335a048c5490a8e00040208091014a016c40288e598ae35c2402c57d18d90246000943d008202423d2c0410002196473d8197033232d4ab647698002026c26d815b10120e4c3848e7b19362c9c29781fb181a03940cb46d5813615b436a409188861964048961901aa089a366c09b0ada341436686d580022cc2366c0010a8e15246858c5718e1175e2a38b30865b1e1c59f420798b60aa46f041af874e17dc32d409b8f4a14a46108a650dd61c5c609809b02b600040d785c912e62afc39e895112b645644b682071892313414a8535188230c4020832d0ed21b3436a82e90f520dec131432d800215042a68c29061605246619567185a4a2c2c48c5e840f308453286eb1826056c00082ab052e37c46d58025065a13046448541061605246619567198a4a2c2c48e02835f1e9431d8c13184229943758717035e16440ad8001100a1d0c4a8894f22b2472c47295a3040e1a5c6f88c1b004a0eec26085d70baa14cc470893d0d662cea472c7a50c7623942948c130002110c225880d18d212bc0eac1d51639081e38b815b0e86253c8e5895122b2255c6af804f10b620146568025040d23963d28529184229943758c13035e056c40287e71846388c70388e518ca55ec60bc951129e255c8ac91cb10b632b23d2ca65182606bc0ad80010f4a2c943f388e59c0e0aac14a82a718ca305c6e447a58f4a2994609815b0002) (q (ReplayFast.packedGroup 6 0xdaa048c0b50136056c0488207000a03340dc843922b2254469a8d4e837338546ef8dbb004a1bcc2a3812f0ace1302066c09b040e001404880b502b6033470a8dbb004a1bcc2a3804d098223e4481885d037202141498dfd0ff239649af8e550e363854379935f1caa1d5441d8793108506e61038005012202d42c8856d024a04ac66a87851931033604d8091016a16442b6815b0002204440680cd1b5e1c6414b804d1a6a253c3c782710372152c6468d930f0a1b646648331095906e61d38207016a16442b6815b0002203458f8b3304ae388c3de862b1659033605a809b0122056c21c915912a234d406682ab1b564dcc38a876a819b056c048809b016a4db421c409b840e001404880b50b2215b40ad8811101e026c1ef8e171ca200942a486ed19360334730872d0dca1c3473181b91b7a1c6414b804d04b637843c28cd7024a51d212dc2970e3204bc89f41b987be081c0668e61000206e2066c3df040e03346de80012a6d03361ef80b50136385c2a48c9b0b2215b4198832919ae1e146f0409b840e02d42c8856d0136385c12e83248137081c00280b50b2215b404d8091004a02d42c8856d238a240c8ac885d12a2239437680cd02b6096ca268dbc84b71bb406682070122056c42f870d1cc633d482d87ef0bde1b4c6ff40cd812202d42c8856d02b6033415585d71bfe1fbc25e905a819b033410380050122377c6f082970e12217c6d340cd840e001404880b50b2215b4154809b91ca3942048c0b50b2215b4048800108aa110c0668703000a314401b8c8b0676161c1ef831f0c3238cc04d825a8b0f0334048800518a2322c1748e0d0e0602d42c8856d02b600042eb8d931c5e32443798547001223f44ae8811101e4a4c3b48e32819b02440668d6484b715fc66640cd816a16442b680cd04b6239462d425b84b60f7c40885871cc10f7e05a85910ada2392192c811101e385c70d87090e5a1b9212dc0b50b2215b412d8e1704bb1c242eb885f1ba60ca46d7425b806e02d42c8856d02b6000422584510a2e0f7c192825b249e455c2a48d191752353c1db8d8084b700046b88c5718f10336066825b1ada357c01b80010896114412e9157064b018428b83df0156493c0fe83da84bb02d42a385910ada000412e935f06490f2e0fe80aa864b37046f28291165d097605a85470dd2353c38c80b502b6097448091c484bb00bc01580610002145c9589087028a31c212dc0cd079506e6036928a819b02d40ad80cd18b2313438981b9188a096c614825d2655096e05a85910ada1e142bf8c2c8373033400084b2819b02d42c8856d02b6000401b81b9019a0184221865904b60c946649537064e36ba192c139016e4824052801b02f2129a12dc33d0ec61154221831f191a152c17a8b648373096c0dc425da2b20972066c547019906e60dc8037016a16442b68001101a099c192830b1ba6151c3c38bf6864b00dc000826705d21ba405a815b064a32342a5861599f6518c9494325806e000413382e90e261ba405a815b0a8e0c8e949895b04bb25449b941b9816a38542a381b884b7018436c930c837302d42c8856d02b6033628b8be2816b02440ad80011ad203343b180b50372096c7168e1518b21bcc191899716260c9212dc0010e060014628852b19164b0412e86cd1c6506e605a8d69019a02440ad8811101e06e47068e2d0de61c0c12d93f30ff2340471b8bab11f21b9438887230e4a38cc41e8e3a84b7024412d87492659096e381815b0002204440786e51bea112c22887250e5238ec5f58db28373096c05ac1b91ad202d430a463d80ba576a30ac0911aca0c941e5d35f18bd0c9628993011ae902d60dc8091000202d47198b3d052e09dc6d940b5837235a4066815b000202d43fc935f1cd21ba41928dc1052e1852192d157074e0f2c73687150f261cf44a789750a1e1f0c2fb8c7e816b06e46b480cd0dd24d7c287873902b6000422584511c060aac1929171016a0f5c69e8dc1161e0ec454c43258e6a1cc46e094531cd906e66b480cd0dd21ce40ad80010eaa1c4c0dc8791040e18f41928dd3188a373c2e487a50e82255c42d890f1a462034287861316524b1c59186d70f7637aa192cd69037218f410387910e26056c00083250a1e247c6ad47a58e261ba40ad9370864b0334374815b26e2313406686e902b600048ac800918520c946c9463d840e1c4c3d289511aae18f43fc9159019a1ba40ad80010f5e0cc46d78dc500122eac6408cf306165a223d7c0cd22b21fe40ad87af0dd2387c66f800900ce4a1465147af8e261d543f791590dd21ebc3c986d68f5f388c671800900ce4a1465347a5819a1ba45f2479181220c8c6eb814b0a521b3601b80012d2e481c6d9833119990c8e00086d51aad06e66b480cd0ec600041038323006e01842899087028209740dc948d04cd0c8e6b4820706460ca46d7863d8e6a01b48c643239ad2081c38980cd0dd2056c0009561064618f461493c718c624040ad8001175630c440483258a1e0c9231ec2a90c790c8e19e87390b920c8a259c3292a6e3102191c001101a0cb2103c0911ac90336048815b0002081c7068e2f0e1225cc6eb87911c5a0334628803704d20dec36682a71bea12cc1c98e3706463402366c00118ae324401587911c5a1e94719815b25a625448ac86cc8f4b00040668c512512) (ReplayFast.packedGroup 6 0x4772103c54913ad06e618e8b5e80131bcc00441a38afa3d3a0adc159239d033637a8004813745fc0748c8e81231c8427b812f130d00161798299049900060008091275a110c228809b000a146c2ee409b813600160028d688137033404896a701362044407870f23ea00049d683950e220dec022815b2b26146ca0785d30346398473486e90e7a481436741a38122146c8bf8541008a564c06696a701361ccc0008711191e0ba40ad81a320b61ba419141a382b6000404893ad072a0114ac9851b0ffe45fc2a080cd191e0ba440681a31ce239943758614834720545f440cd81225a9c04d87291ad9026e00280910002323c04d81a3019a200471f40cd8fde00140008091191e026c0d18e4d275a0e5472487931b6e1c3c4048d051bb65a9c388837b02b61bac148944d12a2253c4ab896d0f1e472c42d87ad064e495c2e98cd11a66503c8ea81f50a12315471496af0042568c04280a58bee046c448409b800202449d683950fde20046b6809b0a36056c5f3409b8002024400293ad06f6056c4068e491b6e184439d8e4d0dd61e4c29185092856315471485d3052e1eb4177896a800b024400093ad191e011422184510b22001404d852324b217b48bf8611073e07f405580ad00b603a40a9409b800a4f0c04840058136024400080a5019a06e40028209187e39420dcc0912d4e00047178e2d187e1c8c394877f1bad03360dc800101221c3c0668809275a0e54052809b2d4e1c440ad8811101e081c7178e371a0230fc3758021095a375c154825b0e7e36cc4ab91f510b638cc1958ce5199a34bc1e494f6840f1644048825701221c3c42f87390372033400093ad064a081c29b8da6840f0244b538001275a06e4387885f0e720c9425686610cb22044335845723a203341ca80a501361c440ad804d0ada021442d895708d106e60008091014a026cb538c5b18a230fc3968c450966317a066c0a501225a9c38780cd0372159c62841b9814a0244b5381b90e6a35920dcc0cd014a0244b5381b9041238b46eb8db30e465ad20dcc0cd014a026c04896a702b6000439c85c90372315c1038dd71bea36cc0269121065238ec3958e32840f1ce425680912d4e000464782e90e1e01140ad88110cd6115c330844b0cb211448e8872d07b2081c5dd825d1b4e37043a2895312ae0cac464885b197a0d4466e959103b20784afa8d1f19e6184c9c6425d809a44846f583291cd906e604896a71c5e37846de872d06523982066c0a50136164404880010c2230fc2848e2e814b1644048825d06d62044048880f0e1e02948fa96a70e5203340dc80010e6d0dae4088091101e1c3c25e80a581225a9c052836b1bbe1c8c066436b81225a9c05283df101a1e341b580910e1e00040ad8811101e0a3c2bd8e5512762c921efcc590e460f7a052c0a507be1ce4048809b00024eb40ad804f064a4d842568085003e12ec62b8a64895b026c000812f0256378462b8c8486d715ec6e040a58e72026c04896a700024eb40ad872b014a013c19284ad1b7a369c62b812f06d65092256c00101224eb439c8325009e5a9c395809b0ada355c0ad812f095a599a2b6c73901221c3c0ad800100420dac62b905b1a1644844048dfe895b056c9b0436b81221c3c0ad8001003e50c44048206814b0244b53872b00024eb41bd815b188a3104632829100b24484624839518c61e4c67a86eb12a225b43d4409b81225a9c387809b06d602942b384ad18a1159e622885f0e5a220a256c00101220dac0ad96a70136159c0528c590dd23114388880d09b615b462084ad05221cac3a08c6505de253a2b6c09b014a02443878811101e12f68fa83de814b48840008091191e1d8c22a844306d60c7c2b684bd000202449d6804508a2199c052456d80020244647876308aa110c1b5831f0b0e15b4719458780020244647850d210e03a48bf456d86d61d8c0008091191e1154221831f012215b42868001275a011422886670afe3334052c05b027202dc90180a5231648540b3ce3902cd15b60008091191e45fc07490870d99159e0008091191e1d8c22a844306d60c7c04d96a7275a001439184ad0a4a320ca0780e9015a062c48a44bd8afa2362256cc5107bf15ec62f436b8122164412ec73b285618d430842578a121842103cc991902329cb188c88816b2134940409b8b22024404d820701225a9c05a872f0136148400093ad04ba0dac1928b390b3a0dac04896a700024eb404d8521016a1cbc1928c8f0ec611542218257063d0dae0008091191e1d8c22a8443063e5a9c05a872f013614846ef8dbb025e0a3c12b432580e2115422b844b0b920aa46d6425d8c76026a05ac0910136164405a82078e7655fa05ac0910136142429087630002323c22a8443063e02d409782570552081a12bc0010122323c4ed80e928562cbc31785951671081e71681b98af6395205ac091013614240dc409b80e21d8c2c8809100024eb43878c8f02b6115433584570886112c32c845122fe503c3088573291217ac074839f0136001442f80b51b5a2c9204dc091000219ac3b1859122fe323c32c857301d218440ad809b016a06e66eb80cd8af6379205ac12f1411026e04896a70e5e1c8ca07866b0ec616448bf94890c22056c6b68d4f19d6355c374802104b5024610380910e6a505a048c207019a02446e98daf0652))) (q (ReplayFast.packedGroup 6 0x16c958839b19d6352c6ad95871b01172638c8c9900021f4ca2d860f0a0237e47f68e4d0dde3a2a2a9cd830d8e316c1218c9104ee014c1cc844b088620345be439987321b1cb3643999a9e1fcc6ad8d79196635a40338501187204fc9e592a31a322534675405398b632441218d830fe631d43f38c991a9e356c65b8d810e32014c4ac91fe84ef090c6488c5b1b0609dc0008d4f1a96356c65b86ef00a625e41cc427798b632441218c990e72000413b82db1b06353c6ad8c2907331f9c6c0427798b632441218c990e72360c000844308a2016c1cc82d7256209da1ccc05b18b600042218451027e4a8c1cd8d4b1ab633ac1c08b8c84ef0e6c58387f31909090e2a98c910e72316c000827705be090c8a1872f073220342e48b290f0e35d2121c55319221ce462d800104ee0b7c2e483990cc2112c4068451194e01941218ac084ef154c1cc8c5b1922497439c844b08a2017c4ce8cbd04ee17bc90c897a933b017c2a983991922497439c82770bde31146b28d750af635a22f7cc711aad154e62d925d089611442a9805f056e47ac653897b03e6468a2a9cc5b0aa60e646c18c9124ba1fcc000845108860e6c642880d171e30c42f78069133a0a0c945878718bd30c6000845108860e6c0ff8d19149e30e40ed8cea933b00044ce8df51b2a38dc71d8d01193e33d24cecc75000248ac4a8917b133a30f462491bf186126763c382771a22380a2a9cd8318b600042218451185a154c3f9839c8aa7360c62d8c910aa61fcc92e8739000241946b28d4b1abe325468e4553a4ba112c22880430bda135c36c8553232a005c0ae82810fce0f6a2a9c00103b235946a5899d18710e6662d8c9124ba1ce465685530896114402f82b7194e07cc9318919073132f602f81f3013e329a656cd831922497465686c7196532b62218c5b089612ac6564cb39aca13d46b44cad9b06203441b4ca98072134a653d38307b609e2651c0230096021a468c15d03d600d44684c9fa30246fa64cc001193e32646c74c9f80020a8414a8d8699370f94aba4c9985420a2c6d54c959ab60e0c6bc4c919ada1fec6c14c8d806a01740ae81d30c3a0662642c001190a363c6d0838519dd32168eb8383070e33e262ac00118aa362c64282f91bc1294602f82bf256128960ee8a4b144a06b45284c41808631023e2ccc70f8a2202644c2b727ad3206026956e98fb029c01a822898f3051493a4c7580021bbc3758da098bf00046ce82a318bd0e66b59839898e300046a58d751ada333c63c4c6d85760f2a634c4f705dd31960978cca98ab00046328c551b31319617982f11935318e02f83ca98b71ffc6c14c598de600c4179953a98ab0bd463e4c518f0e301a626c2cd123131160a393dc95832ca46068ac0988317b40cc4c3f806a01740f580a6985b017c15b92b09853112c22887b907b2471a613c161225a10ec2534c238b3a12a24bac3f312e908560b8821486df113421f839a81b303641b74c2181be4c52234cfaf1d36076c7b543df88d20f7a60dc0252b92021260bc01324892f8e2cc8be2982740446098ea3051e400a609c2a905223a5a606d281221246ca5f9c34d2a3d10d62ce91ae84031a6440385bf0ce61ac449e8989124e206440b8601086a08025f8c6b9127a26249404beba6ee24fa5f4c45d07e6128a5f2c6a510412eee750901f03c23dc25d4c57b2099228614f88a09677196433086c8904f125c4134af781fe2bda59cc6910d652c862478b2096670ffc8cb4b31a00e2cb682f83311e9d2bde57b94128c2306943084b2baa221aca590c3ff11b52c7e98c82890546425a553d073154e0a6414e828521192a9e553828728e5208e2498822963b11bc9c54b1785f20bc4856497b92f6359248dc48b0f0e041448d4b1389ea140476f4b0b81d215ba39dc73b0eed2b4e24a823e925324a48944abf893a408a553d0810516427a54cc82d27f12a0678285491ec129f66e8963c94cb15242a38f18941b20bc36449d788fa12924cbd02b2c5a411a4c3c46f0955239633b88e492eb58f4886954a92a7124c4a949739c4203f24b5c4f91dc1256e3fd87eb1821254e41886a092772364b1e4923a356128a48fc533270d245624c9504920323648d9486d8cee21b247fc1732cf9239635991550b9d236644b86b291071224b284135891204d242fc1930be921161a0884385c220f60848e18901f0fa479a47a588d61e92402c4992a411f0e34494fc8f770db424b8c268f5f13cc75147ad9d36406c279901c8f5312646ea47a586da0ffc1cf479186da0ffc24783d68eff1244a7447798836094c1d0476b891642ba3b4d3b91fcd1d2624b93908e7743f43bc473789225102399c2cb0ea11c9624e900c8daf406c24e900a8da71bd4b4c46cf85e6160a366c653094d0016379803105e6589400246198062473230ac8311831184634a84852c6d17769358d1a8baf15ec82f458789fe50e22b6c35504a60c722b3c88f1246176a29bc6910d6913162a5902e897b3afc84144bb8bb21312259c4ff0dda305a1e3d32b09f624021e1c3c7078512b637582f50e7e25444ad896d275111a60b9816f15010f7e5858a7d02e228b21cac05f255d0dae08e8080864b0124092850101090976025825c86471e3c8e5935904e10bbe027802323c9097601181df053e021a12bc5d917560e1447f42098096) (q (ReplayFast.packedGroup 6 0x241c13881af23f9165e96292a50753410491d8fbd0df60a141368d7b1afe409c1ee8933075a22c41d489f722b245ec2fc85fd0f2e32fc36788750b2e321a6f0cf4f00ca15ec93e90409bbf1c4c09785010af6502c820804b22c23ef26edc2ab1d5537668f58dd7a0be145c2948ba92081374e2bf8f4e9b9f0a847fa4dcb9ef223444a84dc98f8a22846e2cf1d18ea3de26e0d027202e419c057849d178936f600784e49b7702e42ab91a098bf08f411d865318bd36de26a84d70abe15542ef866e9b6b0aec05546438cde501c35e86428f5717b43d54a2d870a07845164db38026003c0e94daf806e4f5a6d6c7232b99152e2a586f5243a3764b454a41853a29026d5c3552985369eb4085ce9b430c749d68570962f11848d641ab962e3c8202ac055035530ee61d94b090db1674436430780020c1a5bec6ad16f925d622e897497c716545f142158cf608523bfc46b0efd12ee01784ba921f0aac4874d9f8dd24a4a2c3c4fb0b0d312e02692ce96671c4c925463d806a18f23edc0130fb529462478b3292f714b452847bb880a1eea1cac2bb072909461c382508ee720bc625455d8aba25ea3b0c7730ec1144e289930085d70a141754d9da84238d257cc8f315f105b6017816c83570a540d54d999b8e4da2243c699090d3616a858d849b2f11ccb134d95861a58a26c7c45d2b090e2e000838a9b1b122c88b4d4d80523532206c29f081934ee0008d3a9b171ab4b074d87891e565a1bac3750f45360e2d28b2497e711fc5f94cc1892620c4a82491da4de33049b5464588fa1914324858d118e24742168d9e9247248c35a4d798f0e41826b8c029220609326b6caf728263d341948f3e9ad30ca482f925720a5356e23f95bb1b21353e89a90069a971184781486d868604144364d478cee118421a4d458ba2522a6a0c5df23dd34f6230867d042d1ff668087fd0ed134e61d187f9073520f63c1883c9a6f1a9c11f4d33911a173a67cccf91e320bd617a8f0905e63c32693c6952369348e1a0849e9a3f1184a3794549a3b1a4c40d4d158fde3042689c787046b042411a4d118d2a470a687c98d2501343627d91489a1720046804d098c76135a682c63b0b6934067f1953920060a247f74cfd99fa34047ca84fd1f19340627984f71f1d33f67418e8109de3a12643c6790a664fda439c873190d33ee23295a88e9f0d0c88d40a381461d3a67cc2f51fe20bc480942f585f20bd47f24cf588760f5a679c36729a933be2cc8a0899c716744d24cdf99be3a447e781e11ec9337e66f8e8503be3e2266fc1dd03b63b624ecc1a7166d0ec61d889d881eb005400780f484634e8c1184cdd8d4e2c1a66dc47d068244c266bc47f0692399c8e14cd58d2e166c26e858e99a3391c4454ccf8d222e32666cdb50b3a44ca664c5a50d7133160d3906c941b42c494047a98d5a1ea244bc6a5141910ce21988971845330e723893c9983042c8894cb788de1a0ca3d8cb7094d21de888942118c1205e3478b8c8fb7006400b96188faf1f6c3eb86e48af3201c2bc857b10ee263440b4cbda71e004c9524cb7acfe31d464b4c9f87e6327a412c6a51066124c41248ad8f0e22b2659d10b21f132b6354882099471a9c9799113047d327e23f8c9daa2a08c218ad64923650c1e183831508b128961c08a2499331c5c37684f10e7932562918707264e479c2184c91804a13f40269564990b0bd40684c75816e00ec8894c71a222317e21d822698971f446254c5b805a1d04999895102e64e72405c049101530f60ed8ca29863019c2724c29a09a3d3c0928eaa971f15c46398fec971b19cc35a4b7d901a12648964b298b7e1a3c3014b078d0216b43644ac18d2a41dc35949d9993a17fc94347a78dee160c12787a70ecd267639783c304f5266e09e921692f71d6405c853e90cb13dca3b466589fa5262328c719009a1bbc14f80230ca209c4332808707d24f14a2646658dde487a328c7190dde0a7c8ef45598626194229ed35d1901138635487cf104107b68bf853d0aaa156c2a08c8f05d2503c9d685ed0ab207b48bf855512f65aec27090371d3e40e42808b2489c3503c2f5917f0a7614f42aa855b0cbe19949d6870f24725adc71881810dca462c2708067047a053c780899b13aa26fc4ec81a71f6a3a242808fb683db45fc29e85550ab61504a078c8f05d24eb42f681ed0ab3498c0c0918b008e018402d90371e263dbc7d98f47004e0564059812101a2003443241eda81e17ac8bf853b0a7a15542ac855b0cda197c33285d3275a0dec022870f12f6267491c95372d6e38c40c086e523161c44396806715823a8c7528ea91d563a9c374879303d92b06560829720a63d2c2bf904495834014800857f1e7d267600090371e263a7c81c82a9055604ac14b8501201a40747ff8d3b00ca01a411e8f47029e44924bdd40f0bd645fc29d85590cca174c9d6837b0e1e25ec3f5903b207e410471886f10f261b943888723207a07b63aa81ec92f745fc29d93ad0e1e1c9c37287c909c525e60a092068fa7018498546d582ba07bc30994c700d6488c24a8ca10732183e20291968bdf0ab4a9b45c9825e509a2a9c2c30da9130e260950309850e662f681ef270909de3188196848753242b984d280a7360c3f3805304ee316c648824319321ce46c180010886112c22883d907320b5c2a98d4f0b92) (ReplayFast.packedGroup 6 0x148438082d123aa18e448c42499e9e01249fd8f1d06d621548bd8249243a0ba482d916716610d46960853920be0cee2c4904085ef162482f42c9a08206e62be904c81233de40dc806300b6019c0328fbd1d56410480381db02b200841d48ff50122405c00782c506760dec9dd82e92b3e416c290926d281e45fc6d690630ba6150482f86f102ee4a4c4ae887a8123011c290926d20c6024c010828f070a024429e904c83733de417b8ff527ea0114803918520820164290940f22fe17ac8318351202e06e414182cb05923aac813802109b60e1429e904d07fa219229ec4db27f63c74094808107fb21648b287fb07fa419a0dcc2f71fea0114290940f22fe17ac8318351202e4fd480381b90a421c04960450b8796409a1a8c5410ba60b14acf8dad27760cec82d905f05d20dec37887550eda25bc4af42f79ef20bdc803931f202e0d4482693fb27ca3c7482080d385e200b43f68eab053604a4027850b057a409c26d80d286a33de417b9007263e405c016870106a214843f68eab053604bc28582bd204e136c1c0853d0bd6134426b8541007e3c741788249114e22ac434885b239114f67bc902707023aac1229063074234fc4cf804f03fe4924820450b8fda3aac394827f0fea20041d39063204e136c1fc4351a63e046c2c890170a421fb4755815705364a349f7905b20821bd41798c6885ef002c80b82f71d560a2429e90410a1647cca2d93e50bee417c826871b06a204ec78e854b20b64f841679027247a165e3098fbc8a7b002c80b87011afa360429e904d028614742dc81130d7a00446db453d8016405c17b8eab05120d4427b811b027632042bd8f1d10aa417c8bd937b243a416a1d4c00b202e0bdc755828900461c0400780631f7a148493c926d09ae3de483185d303b6056443e43518016405c17a905505ee3aac1448351059e409c1d484ed09ee41048f9945b24f2184c2fb905f1ef257fc7de43a985ea4154005901705ee3aac1a882cf204e136c1448023009a021c42a917b27d6418c29e8f792686142c8208113016e0ea229ec2f520aa002c80b8351059e409c17b8eab0046013414484db010e21648b2885522f60e0466982e9115d136e0f092791ef10d4617a90550a420d421d4c57b1e3a417c696937b20b50d4617a90550016405c17b8eab05120d444ea812b8256486478e435189da13dc820945b23e6492493c880120be17dc7de8f792bfe409a17bc05b027e0b449cc42f585ea3c7417b93d31d550bde17a8f1d0016405c09d80b711d2416c14586ef01fe35ec6bf80230a0234d44a8894f22f61e3c414824f05ee0bb4a33857b2082019c90c42f581fe002c6bd8d7f05ea3aac0268501025631ec29e42f58016405c02d813f0a4600e4005901701520b348139259254a4a8c8318fbd129a3de20b5c50d0c4630c2005c00b208205ac75582f520660c9c7a78cf703710bd60b58eab064e3d3c1a8904d02820bd21a8c3271e9e05ac755800b20820a141a8905f28b613b428c820720aa4ecc78e4351864e3d3c0b58eab00164104142871b06a2081c78e803302724e4c82a85190b2d0d46005904102d63aac03084ed09f645cc82a42f5864e3d3c018816b1d56002c820828527ca144c82a82f51052228c3c78d6927963ef217ac2e905e60bc482d8f1d0aca581a0b5c00b208205ac81982f520aa0d4427e904d27ca23421a8c2f520aa05ac81986fb009a002c8208285064e3d3c9f2904d025e0ca464895bd20be15042a382e92556416a17ac16b2066002c820871909fe3164194905b140e417a0b5c023001641040b590550dde0ca4193905f1e9e516c276850704b641320b5c00b2082142c1938f4f28b606e2049c801204d002e122809302d613b40058eab09e640cc3808801067a09b416a92c103730ca482f400b82d613b40498721050a002c819803109de4134483923b204e06e445882eba2f609c69f585f883730c9c94a8f4f1f7a016c97592a4801705ac27680930e420164142803919061c0426b85410ba606e408d925924f2418c7bc802d0766228c453878f10d2232419382711e9e04e402d8f1d05e20344005887d03b202ac169902707da0d420dcc0930e0205ac276803909ae174c14292a52476496493c8fbd204e418c7bc802d02b2077443e416b81260cf412282eb1d5606e4826852b075240cc0b593fb20b60c7417a8b5e8753024c1758eab03724134295890709b60a1443a83a885d7024c02c8a41209a0bac78e8d4d0dea0ca482d937b20bd29060118093050a15ec097905f19021c8c42a917b0da6478482d42eb86520c9c82f8f4f0f1a04f405b81150226018c938409380b24154377809314823aac011825b1a9a0bac8264a41a0aa024c39081b9209a29046434093a0aa0cf4122826d09da13e427a84f11d56413481989070072024c02d88d0990f415419e824504da3c7417584ed09f213c47559033120e00cc2b1809301ea559ca1d868708ea17b425342eb9e3a1bbc3908059050a35ec6bf89f71d56008c64383271e9e04f405b811300c63ef419182eb010d321e377927293ef4f4c46841b98e4215f47a781b920aa29044fb41b98afa3d3c0dc89f7a7a63c720dcc2850af6417c19e82450182081c17890330a4a4dec0dc4907828223461938f4e90eb06bc7bc85fd812e17e63fa9062835f1c8402c88d11162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68a0adcf79005a008480b80390a464964166930703fa498c0558c7920c63d3c7de80471e3a0ecc059815a83db009c7fa8021202e024482a81ed1d5600e4166836a83db13b4048905504da008480b84f90a02410482681ed0022003cabb93e3166107b601090171afa36047a9905b03da0ba417c8f1d263a158c0a486d92876559c8c885e7280e13a20f6cf5320b6024482a828b1ef200b41368d7d1b0220a4453895d03da417c5988d9f04fe150436c84d483db1cb43c584e30db618346db40278042405c04890551ef235f46c080450e1e0b046c982671e3a0ba4013823909da503c8bf85e70a820dac755829709f241040f6940718623d3cb5b811d01663ef4672885701a10dae27681fd015624641a8c061209a13d48204239808a008480b82c10122415411c82971d56148c98381fd015624647a782cf80c20b2211cc021202e011438782c104ce35f4134838b1b263c74a089063012241547bc82391d56148c59242398dd6013401387432622255c1d3885b010e021496d81d903b6046c7a78fbd046e07320bbcc29281505ae38c8713200e417c03682b52515049615593611855047e0d1904c81530a849d24089a4ba401a010c0a90bee0224820811f1e9e008402d81251fea1c3c022809120aa3de4291925923aa188c083906301561bac0b582b1209a401c27a8d0724c247f2054c089208200840928ff5008a047c7a7809120aa3de4291925920c605ac82684f5015105ae4bc8141058e0ac49529027200e25347de40a9812241540928ff5008a008408f8f4f00b6148c083925920c61bac04490410e2e02a43a0410785060a9c28540a9824a3fd4387802123aa174c291811f1e9e016c0228f7912a2253c43c810704d202ac054926306f6076409c8fbd1e3a05640138176820f1e3c04890550042496483186eb024a3fd4291917f0a821c3c8ea85d30112410438b8045023e3d3c7bc8d7d1b020a0c16382b1204e401c1c28eb713ee49ec7de8f1d074e07cc25681d120b608e464a40bb822608dc05d4089804204947fa811f1e9e024482a8f790fa61cd480382910e1e1f4c39a900724be1434388805b008a05ac61880ab0bee184c1638fbd247a409a010c1251fea047c7a7809120aa3de46be8d811d560084044810720820b3c2768501281e45fc82685e70aaa501c61842cfa00e0b3c13f83290e5a417a167ceab200e013482a82a9059d041e7558089200e0134048905505523de401084f9020e0b3e826812f2849041e04890551ef200840928ff5020e416ca308129059d041e02295928113024482a8f79004204947fa810720b602248209461025e04a482682cfa7fa3c72044c09120aa0b3c82f8713020e416c37482a9024a3fd408f8f4f1ef21cd41a8827f0e8241344ab885b01110b3e083905b0122415415481251fea047c7a78f79289e1cbc157902703c20dac820835104fe0b3a1b5c2a909f21c5c5438c2a84ff141c1d24107820e57b482f41078122415415481251fea041c42d895704fe512c826427faaf22a22083c09120aa04947fa80451ef2041c044c2a90a0204bc2bd8ce5011241047de81e125ae409a092c11f1e9e024482a8f79005a002c377829d200e049475583a920b61c1c13f895122f656ac4148f1d05d200fc2b5899b011641346ef905e84ff3aac82a829d06d609fc820436b8016401c82a829d0e6a0d441b5873523c10ea6755800b200e415414e802d048a0cf436988ab22f6216c4a8827f20821cd41a892f9187a1c4c7de905f289e39ac959435189da0e9213fc4f928650496005900720aa0a74092917b12a209fc1a8904084ff01949db4125853a56ac41486d31e3a0ba482d856b2499047e08f81251d56143428f82c8824b047c27681251fea024482a829d1ef200b40248123101634a413f885510b63c7482d917b12ae1c1c2b5882905d2022c1b5d2d120bd047e0928ff50016401c0489055053a3de4016811f20b61b4c8bd89510122415412483518dde1c5c39f427f812241540928ff5053a3de401686d31156216c005900719ca332c7de8ca12081047e0928ff50016401c04890551ef20cac82f872f053a1bbc19e8707251a3c7408f80b32b560bc46b888ab0a82216c26a800f007209f41408eab05be33941e48fbc8493497482041259ef209240108124849309fc092ceab024a0ac402f9537049209f213fc09120aa3de406981e103b6409c7de812507920abc96b806904fe0926820872f05ed034e15480d309da09248208507059f1724826424982460114a30857d20b6041eac9904c81a70c9c803812322fe497482094610afa416c2b0904c812302447a78107202e034c82093ef024b0c9c80340d3820e405c0488f4f0e023de4092904d27f6147478e8027064e401c12484d522fe003c0698ff484930c9c80393fb1e3a02cc08f851d0e0215042b0905b190a21ac455858920be4b0414182b3243a3fd2092c0910345041e0488f4f1ef2092482681071d56211c1a841079ef20244124904d1e9e041c09283510e4e200481382932a6a401a092cf7901223d3c124904d020e01c42be90411002492481381ff09b628e2083c1250042012414182cf0572409c80384db0102041c7de924906a315f482042498a423d3c9fd88011e3a409c013836b1d56136c1a88283058a0ae47fa838104910d46380835086d7) (q (ReplayFast.packedGroup 6 0x1c4010833d024a3c74069900705ba1c643288c4b1fea216ca1e818a81a7007c01384ed012241040278d291fea05ac03280691e9e3ef40ef80d2824b009c27680210372024409241b9867a1ce40389027200e0b743288ff5287a418c3758055064e06ce7de8c751e9d04968209027024a05ac03481b2824b4104092905f067a009c39c807105be513c7a7857d02ef146c826416b8256405c15480912082013c38b802709da00846be8d810e1e05ac813812520be05dc78e801f02525184042905b10b656744ab935b20c625a4617879b0f3210c4183881f0f1905de820817703673ef40ef82a90e2e009c27680210a361eac826905b150e21920bbc0210086057400d85ed03de05dca15418b92ae4d6c831416b855e2022095c0912082009c0b5905f25160ab47fa851b209a15f47a78ccb023604aa0b5c09120820496013851b1751024628480278042010c9a190630dd6009c048812502d63aac0c58ff500464fac8bd89510366532482d8b3320be06e4915904100da4bfa0dcc4f90a0241042e1904c836717b4010418bad3e00820b5c12500424d0c8318091004e1bac02185ed185a20fca0794c9202e15047fa905b05e60e0c12588a722f625744a895450ed90496010934320c6024437590070bda503c7fa812500aa19447de8eab03d605aa092c0210bda503c7fa90070122009c9a19063024a3aac27c802320824fac36a88a31f7a1e3c4824125a00e00842f6940f1fea002c80b80432992416c048802703f205ac7de8905116245ec90e81251e3a0514056416b8086057402e818b0035049601081f9200e17b4a078ff50016405c02194c920b620fc04880272686418c90e81251e3a029c2b18350824b0b0c0a28ff51e3a00a49f5409180420244b4f8ff48123409c01380212686418c3758043012204940b59007056a0aec80b8eab004617b441f94c90a82416c36982f3114e45ec4ae89510eda1b443a0418b808620fc0bbc781237505ae81380910016405c1668eab009a1c6409280270042010c6be8d8103f617b441f94c920b605dc0b585630aaa157c0b0815d1e3a190c7de921d1a5a410419188a2824b02440108d7d1b020494803800b202e0b3475584f90a02410482681fb0bda05ac41f81610aaa157c3214125857606cc755409181223aac0929007031606ce27c82488317009c5934125804207ec09280911d5600840218d7d1b0217b441f84d70db2062c27c850120824134a0484e88317008402185ed2992416c41f80911d56013438c80271afa3604519817702d6158c2aa855f02c23c74321921d2082228c191815d1f7905de755804d0e32008c01380212686418c375904d05ea05da092c0911d56009c0108043002e049482080670bda31040b5883f032a0e448268c2916c637320b5c0430bda310441f81950722158c2af8226824b005c02687190046009c010934320c61bac27c8a33047241340928f4f00c63ef419188a311723102092c00b202e162482f812513aa047478e85630b69049608d814905de3c7417482f922ce416a048c021072a4abc0fb900700b601840058f4f2082405c48c81b8804f00841418027204e02447fa82a305163aac1ca900681231c3c40440278506008402182ab05420a547558ff5200e36bc387940f031609a2010c09120aa008480b8027204e04940b5828305560a8414a8eab1fea401c01c92591b5e1c3ca07826704d20c24a528db882d706cc820812502d63ef41d48027204e008480b809120aa3de41b590631c5625347559007007247ac556905f02962ea21b5c125036641040139027012241547bc92590bd63aaca0784f91856572c7fa4125836641040139027012241547bc84ed0a460494755416b804e409c048905507520dac6e7816a8753024482a86ef0dd63fd4673906282d706cc8208027204e024482a8f7906d63fd48df88ab10b605ac83192591d5613e4615416b804e409c04890551ef20dac7fa91bf22f625440d9904102d6008480b8e2b26b63aac27a8039254a052c826436b8366410401390270042405c04890551ef238ac75582c324c506ce01390270042405c04890551ef214240d98ff50bde503c80385eb20c6253413fd6b71f7906ce0b58027204e024482a8f790dde46fc15093a082d7009c8138021202e024482a8f790e2e1c643899041200e417c28485ef194231fc8f58ff51f7a17dc755915f237e012c0ed8159074e06ca013c021202e024482a802702b71c5c0b59040804f008480b8d7d1b02009c80382b502b63fd4022870f194a17bc69d8267208201941808f4f03db267417b415b8042405c0139007056a07b4755809120aa0a8c0ad41ed8072148c631415b82b61fe4831415b8042405c0139007056a024482a8f790766228c43f815b03da3aac01c836a83db13b415a84f920824b8c8ab8c7f25223ef20adcf79076645ec4a8809125f24152013c09120aa3de40138ff5051607b40ad8eab04fe0044007803f1e3a1fe483183b31156216c64092db0236044c7a7427f804e3fd40489055051607b40ad8eab009a00846bd8d7f04fe3c741d490630e1617ac26b85090a364104826857b0afa4d7444043a98122415414586ef07523de213fc0271fea024482a828b03da1bbc7bc827f20c60ea64b883b284ff024482a870b0bd6136426b85630a124134820823985ea) (ReplayFast.packedGroup 6 0x30e01090330a4e09c4455917d115232fa041c081200e0a4c0109033004a13cc82092491f7a1fd40ef83ad07f2418a040c0212066020414182bf05660ae415e8eab1fea405c8138025010613cc27e9041209a49249f28fbd1e9e077c1da82eb10a9020e0418f79004240cc04082b31fea1bec15f8eab004a0af481382b9202e0a0c0619041009e353478e80d310aa45648bd8cbf019a160c067854120b60ba482692ab0bad034e0109033004a202c12e81b2819f0084819808105663fd437d82b9202e0afc75580c32082013c6a68f1d004a0af48138283019a160c82d82e90aca1df2061c0212066020415f8eab004a0af481382b9202e0acc7fa8283018621548ac917b197e03342c193eb0a82416c17490630fe24aac82f80cf0a223702067c0810572405c1598ff505060afc755904d0656062a061c0831ef200848198081057e3aac01282bd204e0ae480b82b31fea0a0c405825d1e9e3ef49f28c75209a081c78e4083804240cc04082bf1d56009415e90270572405c1598ff50506078404188ab10b60ed47a7809120824f9482681fb09fa1032048c4f3185502063948021206602447bc81211d56033c7fa8081202e4c7c7a780491002409c450829f09da13cc3a890410dfe554c0369063213228b2040c0cf1fea020406181211d56008481980911ef2048c14d8f4f27ca4104279804f1142025c0b59026819f02040908eab019e405c0918f4f00ca4fd2067c08102423aac98f966b1e9e047478e40818186066c0908eab004240cc0488f79005e1ca4067931f1e9e0124040885522f6200481380831fea149cae64083853e0c3a040c083010213b4ae68ff510020a7c81340cf833604847558021206602447bc802f202e033c7a780d3120621741da82a50125034e0699016824b149c99a40d382423aac0678f4f0092066c0488f79004240cc3fa9063175634fc2798ff5208201b49fa40cf8186066c0908eab004240cc0488f79005e1ca46fb93e5074e4104279804f0106215442c915922ca2eac831819b02423aac40090270fe20fec83340c3a09a030ca27905f024a15ec06940c3a09a04840fd81b9204e3aac0679017054a008481984fd0336055406189d4819f02447bc802120660484755904d09fa07ec0dc9027081a3fd40cd802f263e59ac7a78f1d009202cc2a4808310aa219c0b680ce83f74134755812f18524c7c80b41b982423aac03a8fbd0096008481984fd033602447bc802f010621548ac8bab02d5066e0908eab01223de40f081db204e01d47de4121804240cc0488f79005e1ca49de93631fea066c78e81b91e9e02cc0fd904d0a92048411c901723d6417c12480d105f2416c65d8519067509262a486fb10d621a44b088fd2d16331c82d84ed197508e67a78f1d209a048401090330a9202cc37d833d05e2054c6b882992476409a0fdc021206614ac99a905b0a9a0be411c81fb202d08e629580212066246495f84110dfe409c83183810bb218620fdc2f9004240cc2a6802f2a8e21ac45587f504a2418a0dcc19b1e3a008481993bd1fea1bec02f872901223de498f944f202e417c0dc904d0a564cd482d854d256a25848be87f50976418a0dcc57b0371066e02f803303f6066c09c852d251d07ee29595c483373d3c019805f209a066c0dcd2a12081066e02f852d18da4ef47fa80911ef2409c2fc8021206613bc04b8299202e16240bbd1eb20bd0246048897b1d550246048904d004240cc038802509fa05dc7de804b03363fd49f993f5287a409c032906303be30a437b808310aa456426085470a92416c53f8f1c833705dc7de8091209a024c01090330df613f4012829f04ba21548ac917b0cca1304126905b0a820ba4955905f0afe062e0109033004a1bec12682e909fa13042a0866520b64aac6f0905e8123149c048412b85ee3d3a048c97b1d5602442fb8729004240cc99a8c7f20b6410427987f520c605dc7de818b1fea4fccae693f5204e405c03282a502563d3a0c5c02120660094049825d053e22920bbc729228505ae3fb906281232004048897b1d56409c3949537228641047de81df02d60a7c1528ff52b9a405a0b5c021206613cc591862d146504ae010903309e60094405885522f61b3c2c48ff528b2417a092d44f20be15ec12440918122034e28a90408123590c293811e804f41340d1904080430084013809080ab0b44165901700163fd2013c02700aa148c755405580420154048d27920a9015602a900701224104069904d024a3fd40b580650345049602a9007012241042be8f4f00ca04ac632901681a7146c0134055804e146c01381250992131c02a80710042010c0698ff510120e4c1608c73202e43f46d58327033657c49788f4e81a7034c42d8957052e1c6401384ed25f10496069885b12ae0a5c01384ed004225a44b3906281a7009c276807101a63fd4640851b209a0bd461440d380aa0a5c01384ed00421c3c40483930582405c6258f1d01a6131c2b18d43209a0764a3b40d3804217b4a154055852e009c2768021204e034c32890171fea05dc0928f1d061631cc61790630dd601547de8c750316158c0a4942b195e03e20c5cf4f209a15f4284904082ef1c6401384ed0042214c42d878f12ae24149ad8fbd20c605744b48c2f21fa17ca092c04d09da22040bb40d3804e13b481382ab0e72))) (q (ReplayFast.packedGroup 6 0x1b7c17383c304f102a6061904100aa415415590270552405c04880212066009437683c719323c744a880a922b24de482d40c380aa415415590270552405c14b8d21200d020e06180832082033c010903300ae3aac012805520aa1bb44a8895722b2216c68d854101a63c74083904d26f20c9482d8f4f28b6417c389811d202e096c6ef9006823b0084819805520aa1bb404987850ab230547fa803b18b63de2083c0d31e3a015482a80212066015c755802512a2456468d8541020e405c0a485b4820f255c42d80832082008481980571d5600944058f4f28b60e9482f87350652401a069c05520aa008481980571d5600944a891591a3615044ab885b0106410499592db209a3d3c1d28735200e0134b3980848107008481980571d56009402a9055009e55ec4a8895722b2216c68d80850a82046c2f48082819f409c02b8eab004240cc02a90550186255c42d890f1f7a35fc6bd84b32d6e4102061c0212066015482a86ed24561d0c820808980aa415438c80888153015482a82830546315c7fa4093809a012c80392e31f79024602a815b20a9015e048900700be015c9588f790152405c06780932082015482a8021206655ec4a891591756418c3fc87f3204e517c83340578152405c067805520aa024c82087170122401c010903305620aec7fa902700ae55ec9d28dca80af0ac47fa8fbd00ae015482a8717004240cc62c80310dda35ec6bf957b12a2253c8ac917b239632fc3cb95ab0b06137c2a085330b7e3c741748697249a068c26140a980aa41540489007012641040618ff5056e1c5c02f92b11ef2034c054902681a7024480382b70126034c82040cf8126410402a90550506033c7fa829d0542405c81380d383fa4c1c48c811e819f024c8208091200e017c02a9055006e030c083901681875a5c01b89650185033614e8107006e3fd2049c0890123015482a80911fea00dc0498283052a409c066904100c20f2a066c05520aa024c1489017052a409c93a93070187052c08f409381223fd4049905b13c6405c468809320b6015482a802120661bb40488ff513c6405c05d904d0e3205042da85410aca3c7401591488177015482a8719004240cc68189f71e39024e010903300aa415438c86ed0e8225448ac80091e3a02447fa93d313ee3d3c80b8105058605144ea409180aa4154145809112a2022a048c021206600c402a9055051645648bd8d1b1052150417480910efa416a048c05520aa0a2c01090330dda00c48bd824f105245643cb8d1b0016405c38c807126f21d9c2a687a7209a17041b48795029621c409b8a08811700844719032810716d4826408183e632f202ac081200e020c755805501223fd4005901701263de401a808b03ee251c7a780bb255e246416740bb8102401c0488ff50016405c0418eab01263de401a808b03ee251c7a7852b0a320b22045c0911fea02048039027050e020c75580931ef200d404580550a5a493c9f48fbc8127020480380911fea022c01090331002409c14385fc812320040418eab279a3ef40488f7902b20084819802f0116409c0ee82570bf102460418eab279a3ef42968c8b01160154040900727e607e481383dd015a0eb452b8b0f07ee0a345ce8357202d022e045805581063aac0408055200d022e27680831d56022c7fa8037012241040308727213202aa048c0831d56022c7fa80370e0613b4010903309de413496089790255022e400902709da020c7558081200e0084819824500160a1c80b808b208213bc82687f51232260483183a10c723de41c192a68117008481980310102401c14380831d56018492492b10fea3ef47bc906303ba05642ec887c8107024c0409007009a008481980251af635fc14980831fea024404588b1116a456442d8909010e07640f081df1ef23ef40ae92492296410483191fd0dee1a5c260927f0a6619e42ea89288123020c7fa80212066020480384ed09e613f4820904d0e4e4f94ae68090811702048038293009a00848198025011623e448191cb10ba021c04281d903be046c0618fbd249241048fe85f71121022e0459041017649247de40bb811641040418ff50102401c14980212066009494a89390e36130482f937b20b600242a38f1d209a59ac9f2809191a2405a045c0831fea02048038293009a008481980251afa3604499927b1f7a0e9c045890b10ba024404380851ef2076408d804102ba452c83186f724fe174c0cc838d072e02ec061c0831fea02040388f4f18522cc409185271b5a405a05dc06301760732045c081200e0a4c93d83a712663ef40418ff523fa17dc045905b26f6417c59883290f0e075c80b8da9058a2cfa045c697004240cc0128d7b1afe1bccb3d84c10b7e32aa041c081200e0a4c0268021206600946bd8d7f0df6020c4508f7901862154429915922f61e3c8e58cbf0f2e160c12793eb0cf20ba41be837f019a413404593e5208249ec8fe82e1075616fc34b8533126d022e83186ff05d200848198cbf0a821e5c8e58081200e002c80b86fb1af635fc7a78b310116416c00482ed0eca3c740a4956722ea410439091fd10760cbc2df88e70f2903360109033197e150404090070016405c02687c50cca3c7482d803b2556156459640c38102401c02680212066020c149802500e209740428fbd0236030c8268dc91851) (q (ReplayFast.packedGroup 6 0x245c475858d0c921aca0d9c481100e0b8422f8872835f433477f8293212d06ae0ad86491235068e67093ab19e5066e80d902109e240720c9c06723e5062e6109375017d022679281aa810f021c04441778d4e071c11f416d8ac2542a0b5c20b184e19ba0adc48b0b3a22b20acc01b0326066406d95e8825711d411341299062208a091c82f17c904860908123143e05d4531412382de05cc55441219522293c0b88b8a823f0e1c8fd824e823b04e4a024107856236ba069c221044610ec067c653047d03363e78da88187122c88a40bb8b56055a054c47316c5029633b846101271a448d6409184de3f0a045c45d1ab502265328f10810f265c53284c481073ae4848907905123b72036c7eb163e4c64838829720fd015e2ce904e80ab11c4835404b8fca0e72018d1ef0cdd00be5fc8b5d1579009ea5f92e7104100861e983cf08b1002e010903300aa415401384ed09e213ec27f9041209a3aac005802f202e49742a98d4e805f002c02a9055004240cc01384ff1d5613c4820806109da0332005c05520aa0084819802709e2410427680890dda256402a9055004240cc01384ff1d5613ec82684f12082002c7fa8553202e144c01786131f7a35a480382b12a6d00be02a9055004240cc01384ff1d5613c482084ed2681002e0179027004e13b4010903300aa415427d904d09e2410404484ff1d560184005901724ba052c80392a31ef246fc451878f252a09fa005c05520aa0084819802709fe3aac27d904d09e24104289905f09da002a017c05520aa0084819802709fe3aac27d904d09e24104289905f00c213b40fe8c4d202e483c7fa800b8016401c39a832b074a3d3a013c05520aa009c9b08055004200bc02b806d0a5e41348198eab004a009c82a83251e9e019c018804d200e1cd4025403180aa0084017806d1d5600c4813903320aa243c7de8025004e41341928f4f010e22040f08dc48063015402b8021005e01b4297904d0062405c8198eab004a009c82a80910126020c4a8895722b2216c68d8439265602142a0905b1e3a0474614408380aa00840189017012240cc013933120a901b60109033004e015482a86ed00da410438b9147005e3aac0369041009e009c0109033004a020c042805520aa015c56f8d1a8107015482a806d20821c5c0109033004e50d2036c50f00ad00c60189007004e00bc755802120660094041895710b6202c7a7806500ae0154036904d0a5e04bc39a808a80db00c48038027005e3aac0109033004a020c4ab885b10163d3c032895122b201b40048f1d016e04f408940978d9a08fa036d05b0b2200c48038027005e3aac0109033004a020c4ab885b00aa41544a891591a360eec4a791cb00ae35ec6bf95ed20be1c4c0368679004a013cad180850b0a16042df812927ed022e042804b8096165c2754083804e01543a29054806300bc75580212066009402a90550dda096c8268057006201b62879040806300bc755804d00aa415438c8021206600940138d7b1afe00c44a78957261212cc8e5885b1f7a409c19395a3010a07d40528f4e8063015482a8027011500be02b806d005e405c0189007004e02ea018c05700aa41540188717019d00c6018802700ae0084819805520aa1bb48a48541010641342a38d0320b63c7428b90410afa3d3c9c9924d062e3fd2018c057004240cc01580311e3a3fd41588c5720b6025c2a3806c812f009c010903300aa4154376802b1e3a00c47fa82b118ae416c3a0895100ae22143aa85170a52417c820904d289e068a017c027004240cc02a90550dda025c82d8083209a151c05487411a1a340c4a7801d005e00c478e878f1ef23fd40a2830b05864e9c31e83931f7a409c48281f9273e401a054c05520aa1c643898177200d025e02b806d13c63fd4054905f23d6401c02a90550e320084819802700ae030c83180971ef2145c820857d035e3d3c09f81150f1a1ab48dc40c38eae008481980310e0a009c010903300aa415437691491a06150478e83130ef502a6010903313c63fd4013805520aa1c4c041904d1a063c749c98dd2810714a402b4027804e416c05480831d5502a605490070506015482a8d7d1b020aa415582a3202e409c0618ff48107009c82d80570106375a054c05520aa0a5c14582911d563fd44f190168107015482a80a9202e020c803829705163aac4f18ff4810702a480b828300aa41546be8d810106030c8f58ff505463aaa054c05520aa0aa414882a71d56401c8f69026804f015482a8027202e0aa414882a71d56401c813805723da417c05480cf8a2e4102054c0570af601b6294904c804f015c02a905500da401c14b828b052a3aac7fa9027006e07f428b8529128e009a036c057004240cc02a90550dda020c03680911fea0a8c755805f03fa258c2948f1d078e4132036c05701060a0c010903300aa41543768d7d00da4a2c82f87131a7600f40f88f1c8107015482a90271bb2376a036c28300aa41546be8d81002a003c032805f00da3d3c75590410556409c6528083060207b2041cca504ce1b6436d827b05ce0f0a02bc0212066015482a86ed1afa360402b8eab004a020c14182a905560a5c1519017204e401c7fa809101524134061905b0e7a25448ac8d1b0012150478e803d06160524ab38d3a81871c24186959f04ca0044007838f2246) (ReplayFast.packedGroup 6 0x4dac6d4945b100a40dc4ad85588acf1e1c6004559a08a156427c8dbf1d4103be077959b1b41156681b904509e213e481580391d4114d629a85398a7213c43d74539a07213fc74f4535a05240b427c8e9c89bf1f3c41b42ff85fe26e44d1816f13dd0ec6a0794c906410b168278f7120023ed43fd87f30ffe4114825894d203d015e316862100ad072e4fa89c503930424a8640f18b2a283a02bc1c901e2015c87e86af0b6e1aa440985f70f9e002c3158cef1f6a413c3f987fb0ffe412c822901f0f261c543df897712fe25f44979159116e24244aa89052002497430d90370a720ec42c0902a8393067c07886af039243f42db81cb0c56184c6778c3f0a69072e35790fd0b6e015c3e7800b01e211d411080eb0c56184c677943b254a413c7b88ea1206e40ac3f987ff09e6412c365901e8393015c3e780f1101a11d410586af122a12640e28559039236a4315861312b61fcc3ff8cef0b720b1461f81cb031a480422c85670b2e57b4a648eaf05b615844ea41cb987e184c0e581c50bee31040cc85610082392c26f42c58ab20b1229ac83f206e3a8481586b909e624f44fd8cb3139103c631080f08a3f1a54b0444df85b6170a26dd0df21263b844a290b4877f04147a44379a5520de43c540f180ae1f3c40984750d5e17dc31580f10c2643f4005859d0b66413c81b87f30ff61c7482590450f261efc4bb897d125e45644848955076240ac41f943b04410ec6278957b0a6a137cad182831ee2011c9588ea082570efc81b800b208a407c81590010dda136a078c62b00ae1f3c40986af0bee03c492e90fd001616742d99001209e3ed41db87fb0ffe1f04822901f12fe22dc48240f18c56015c09580f128761abc31585b30b3a1f3c28f8fb5205640dc00587f30ff61ffc38e904b208a407c3c984f1076104ae35487cf0256186a2e1c3632c2242122e0c75d017a14fa1f0d44f07c112e6938819f29ba079202bc057143618842e184810d2612e4315805721fa284c5078a0b0a22252447a862d0b81170e02b8a028973015c50c8057097230344e544b98b86015c87e862b0c4207cc2c086af0b6618b44d38a13141e282c4fc84b90b3e0fb487187ff216907ce20281f28b871abc02b90fd0c5618842c089fd13f627fc25c859f0b6620dc87145c1934e2fa44f9412b8caa04aa2cbc44d1aed0f861b683e08b0b1dd44db440d881a06ba2c1c56f0bca15ca2c0c475188e36122bfc7e30fd20e7a2b5ced91d860a54779456780024ec22b0d0db0b0e25ac868455981b615621bcc37905c9157e36c87b68ab303aca9545538cae02fa2a8c5cb0f45152e1a78c1e8a7b117464d44d581b6135229cc4750caa173409584a701d6066228fd5c3209d015e87e86af0b6e015a28ec0a7254a016c11e4519888e508490043b984de0ee2288c59f23511436244810906d1142e90084588a130c6418e86fd2909141e245836882b331bc3558491047e071439b8491284211d4089914d00220564b4744eb8d2a213c68844e9802e003c0cc44db89e22c4226cc6772d051356075801a899705cc0f244c78f3a17c2262c40104a60db46cd836f267a4e5c1718e12812f06dc0bc809680af20dc02b44c3905a06aa260c6dd264512ce2658570895b11d4af1443991f6439a206c2ab1d8d0ff6180830908b10fee3c58da887f34a0460343cb88ea0e321e3d303039d021e0438996877701ecaeb43b58dfa1cea1d9d43b107e4a7a1d5c47307190ea606084b70aa10ce623e893d129222fc47a9305067106ae2ce81aa874f124c41894e8872f06945604395833e4d2a1c8c43d09190976418825c871f53dc13c80692695095e465947f0d06082c40686a5234e20949568dbb04ae53bc33742e78f0e0b9a1c6c68328f6129c01d80b7892a05dc05b92f286ff11bc8b6436b9062528a1b4c7870b2a2eba1a8c48f080e261a19dc6930b2a14cc8d981090f0e2e42192c3cf02c60c92197c48108be4a041a09100864b01a40e943238b2a1e1c54c43178cea535a189c8350b150c3e46788bf08f60d14137930e85eb1cc417a4151813e0542183c70b09a10bde3da87a485eb13ac420806715f50bc615a9110859f124435582cf0e6d0bbe3dc950e83431f5c0d08cac81db0374076801a85db126448e42718f86039c34495dd02f209c2069c0d32a46060c0bc82b485d71aac2e38687041608f48888c712a56112c96a42e785c2030a0dfc4752951034e0df95212a46034c222843b021a129cafb8c20859f31d411f42cda29a45420e6c78306920732164c5cd038a05f49a442c588ea0882160c2b518bd0af62ca86b284e3089c21d82b5047631c40dd827124290ad60869312856354941509312855f0d3423f92652a3d0ab690a927083170a8424a8687047644440e1865f1842062c13f42a1821a5472148c8f311d6167435c428d84924daa13fc18f253509c632f818a849304341244267838e196a067c491019e4d3212ec77f2bc1096e13783bc84af1af4341934d28fe082c40691a71b76178a127c3572209093629d86e484974daca2d8d8a8493042c0c787c2847310eca3d4207905e03f20fdc3ed1a3d07e60d48d8e83ef1a0c23a889318ea129a0fac67b02e2159ca2a41f386da1f520f8c6a70d061b220f6c07907ea07a20e6c10508fa16743488645235e308c21694d9127906e634888ed11e6)))) (q (q (ReplayFast.packedGroup 6 0x24f44a482c9122e23d44f385d7069243dc5a941c58cea1a44a6b894911ea17ac523405797ba128c02b81c508fa0b241b483238cea1a4419194d7129223d45f48b9a838b015c23a80e50442549c164820d093249c49b5891d019a071402080431c860de42e586df02861ddc04344a38be617f423e86750d220c8ca6b894911ea2aec5f4846109460fb45cd81f3178117f633a832314e517e623e86750d22535c8d7893d12920d0448b88f50bae128c1f68b508be719d434894d7127a252448b88f50bae29bc55c85f188fa118425185ef87da2ef22eec3451b11160623e86750d220c8ca6b8943129221bc47a85dd17d217ac4f48b4b069207cc2c045eb88fa17aa2eec9a90bba29222f5c3412a3d16ee1d885bb140517a641589148bbb03241a194508baf1aac3b794830f06175a250c17117010da6a9386ab0592296c5298a7307ca11741b38369250203fc4c78995047a234c47a819f1eb21282175c6870d560bac06f8c708b9b1a441d1884b12861ac22a9c69314190b2635582c90aa6037c06a82b52a5608f22a9c6ab05921734160952b056a154a2ebc0ff07451736239818d044117261a18b588b7706ac5f04581949243dc5aa4553a222111c2a98c708ad7557c10c455f8212273203ec07d142d149e2af88028a171e7c28544db8a9a18621d1c691294d0b1638283a284f30e0cb3141af8dfa56220acc65324cd043e1b7912e80fb18ac3168621021e015c660846d0bee1abc0ac88010fea1fac0578353015a1e342dc859d17ce01f4394858b04f501f659e81af00fa3fb477e8ec31df63be477b830d281e1c7c3c984db102a1bdc77a8755246d0566315862d021e015c23686af02b202bc1a980ad0b721674162953717ce15842c592e704f249b440142c58b3a1abc2dc80ad167a29bc2c0856a82b318b43158057084202b43fc8417081618840ac86af0a4e53dc2dc82c48a4f065c59e8a6f1a0201e49d68e9d1cfe3aa42ec8bfe881b0f7c51c43bf835e3fb2162c59d077d06be0d78ed90512422a0d7c29f2cc1056e0d7840d1dba0a5c848410f82b2015c310960d0ff61ffc315862d105611b435785dd02b6237c08780ad058a53dc2e642c5a76a360c2eb410f82b2015c316862b0bba056c087846d0ffe12ac23c8447088a237c31087fb0fe620ac3578cd9032e149cac692a5014e017c2ce85b90589149e0cb960d05be0b74a07915f0a6a2b9c533812120da3dac096c1df1cfd043e35785bb2cba1724807810f20d204b20adc1590bba015c310960d0ff61ffc315862d105633041a980ad02b6149a2ebd3b50bad149e35785bb2cba587c29345dd82b2015c310960d0ff61ffc315862d198211b424885dd0956056e2ce86af0b721e3441583531b2a02b48248ea120ca262c03d815a8bbb015c415862b00a6056431086af0d161774a9884910d56083411f9657017a182a16bc25505ad0a56822901f052a40020adc15b1475177639b80568a4f149c2ee45e78b22147a2f2c6d926fd1776b0a85d789d62b0a2e6c5b9024d172ea43831c8b93049c6f480f581ea4f722cbc67514d514a634a88d91a21056687e85291056015c0ac841728e2165a2c0c0792cb114a687e815900ae33042c0841708da12ac24885288b0343f4357859d0b6e413c02b815919821e3435785b70b3a0d4c310862d209218ac3fd8581015a584c4c54159a1fa05642cbc6af0b3a173205fc01b09aa02fa294c59d0a5213ac2acc67517e914a60d58af482b3056402b45278b462cba287c4651549094623f834904a1015e02b8a16839714cc0848afc80af015c0e583b197ba0e164168c0a83971f3c3578057105624541d8800b0bee04142ce81150a820e140e585b887630ec45ee44df8c562f121c2c38500ad0ec602b882d1816015c35785b70b3a0e1641589150b2d09466e88d1082570e1482b40578256280402b862b0d5e172a125c1092ab5072e27685290a1e146c2938e791e8e3d147a5804f0e3a00942ee405780ae04ac50040578c4218b4315812b00ae16945e240578d5e20dc02b81150b720efa02bc12b00ae1abc9b592712a6216742dc91bb0ab23dc454e8bc302e22972095c5c90c5604ac3578cef103904ae31582510c5a1f2402b85c92c9611c435787ff106e1aa4095811519de16e46b3901f1e9226641f681cb06da1dbc24b8749244e0b948fa412b8d5e094441b86a90ff61ffc26f862b0c421724238897304964dac24c927119de16e409595b32a62453428c83b08bab491c8dd45cd822a16dc1df45cb8b3a20722e4c5c90cee308c4a488f508c2170a0e6c7cf039a36a22e4c0571571170e1a489d684a318ac02b82512c96170c4fd89eb136a166434886b7127e2234abe85cf13fe188c4d045c384a233bc02b82510b86592c2e3c1092c15170e02b82510b86592c34886b7127e223487d86210c5a0bfa2e1d64b136226ac34886b7129223d429e964c84a3188412845b38cee2a9225dc6770ce62a7a128c59d04a10e16278904284a31abc02b82e90bee16e4827883710261f3c00583850a8218b43fd87f3032e41148258f710dd61c543c987bf12ee45648bd84bb04a240aca078fec870b1abc02b85b9209e20dc3e7800b10260ba42fb862d0ff61fcc3ff8197208a412c80f8f710e2a1e4c1c287bf12ee45ec4b6825125723fb48bf902a8b2f04541df45598f9e) (q (ReplayFast.packedGroup 6 0x1b40b886f715ba19d42d1868f0d6624f4885822e82e3046c37885a30d5e20c46e1406d80da1bc402b81c502e2096c5eb825f08e619d45eb868f0d6a24f448b86ad0932280c9b594210a66165407f810b0b1a3cf43c182211b5203f406f8e1d0afd097e33a868f0d6a24fc4468b5b18d62a9212dc1710cea015c2fe8bd482e305c40e2c1c517ba1bc412e8691062e24f4885824fa3662bca0e2c06d0cea015c0e28a150d1e1ad449f888d0c8a1b2a0e2c06d0cea015c0e2824f0de21ab424c805724e25084418949f2926543ca608db304c605743f28ff7172d093e5ea868f0d6a24fc44683231545071602b8c050cea1b5412740f1a4e24dac6d9938d0441024624183b880db03c404881710de219d402b806d13ea59544e384990d5a5a44938406d88e21bc433a8057038a2f5434786b51282221c5d181a924e2371c6d9825b06aa392c58d83ef03ce0794038816900da097c180836e84bf1ab424c820d101a5084afd406d893208341c587ff00da304212dc4711c96097c129841b04b5097e725867517aa1a3c35a8941110e097c5d18b1b07de079c03882d712b63aea16bc7ff1a29097e0d48ba284b71f7c16a41c580ae1a1c0e24171874e1bc2048c0f10de219d402b809102e211d412f868f0d6a2504443825b13ea27ac0d496550996271c4ff84990d5a21da12dc67504b62e8cb2a8adc84bf05c450a81c504b7039423a92712be636cc32d41c58cea165430841718cea071434786b5127e22340b8409181e21bc402b825b180a097c33a825d0926074436a88c1106227144df93810352024212fc49306ae0dfa12dc0570de203c4602825f0cea1a3c35a893f111a24f446787130d5a27c42e788c12a1e26cc4d687b903520fa412d425f80ae1bc460286f30c2a093a12acb970b9e2ae2127c6750d1e1ad449f888d0ab103c60788bdc842b094c40684711b360b8c24b836d041a0b94130825f0fb2071c6d483e115f503c60788215049e1bc4379949f139508560788057049e28520e2c6750c8617d2078c6f100ae03c410a825505ae1f441bc8da90f061bc433a81c526d603fc2e643798d0e095216bc3e30de2125c33a82d704ba23044ed83f50daa270a16bc357130d095623a83e3092e28541bc8b8301ca0fd458c87d1079a0d5456d92711b5209549bd81c326d657b416b82b481e31bc402b821501e22f5c50086750d1e1ad44a0888708ea039425c86878cea17f636a8adc879b1a546618316878b0424b0040f18de21abc3438831081616dc07890c886f31a1c50a42158de2015c1bc83c50cea1a3c35a893f111a0de4a4f8171970a173c5514099840616fc83a821502e202621e2ca1517aa1ab4106849708da0d5c9b59271054212ac08581c3078a0f241e68407038e534c1728da90f161b649f385cb006e304c59b43798cea17f41bc86870e271a3c35a893f111a1b544d58ce113850de634786b5127e223436a83788ab3156453c45fd942a17f433a893f111a17d4343c46d06ae20c4ad245f5954233845c143a98d0e08a41d485f48e23117c5bc470b8d1e248a384c36d0802094c1cd912b19b11c163de8bbc8dff23cc475831687730fbc1dc442f83521b4204cc5db085e0262067c1e903ce05a40cf80ce8df701e459e4255863e0c7422682e304aa071c1ed46f780ae3012378c6f11815184656d861117410d461ac83508de719d436a46f18b2a2fc2377c59514191bae3de82008dab122466246d3a4ee23b22fcc4610cee1a5423f86b5124617e483646d180f20fbc0f346cf905624542f444cb87d2132a366d1631e4d1b2e4d78ce113b91ade5bb882d16b10cee0b8833a8d531a5447f469b98d62d222accce1159d0e8e3c183a28aa7120c13795ee80af156402b433b834a327202bc05719820cec60543bb8b3a14a219dcbf5067601f43498a6f142e2dd42d180c906860eec44a433b8aa620ac02b94930675192e59081968677122c2a988071056015c59e833b15e6549c60c87370efe2ef45ba80ff172e14cc2ca878705c20cfc23183670c950eee59583ba8cf70fbc12d46498916201c45e45538c92154c02b8cc117ed1926349805709161e1c40d899110961a5c3248c0d13be1cdc07f867b0b191a5e3c3876a8cf72f8c30f95f88aa7165402b85531982302a332c1052a25196e90d82208c8b31ac4de46438d22455418b462b8f0e2bd21b4d00f06560da2311c3db087a12ba1b4c0ff06d2403a30dc359181d0da6193836888270d6420945538cea154a306c787157517f634883168bf307745f5455f820a157a05fd201017d131623a84c4861f0fac18745c98b92046c67843a38b2a0e8a2f9c59d19dd03c62ce80f082ef12540bb45e987623022287c45d0a1d175e03e8c04874f11ac1d3411d80b604722bcc69d0af1171e22f8af8846311fc11841eb83d632321efc1d907bd160634d893a818703fc061405780ae18ac5f141cb8cee118449141c58b2a2f2a02bc1c500ae0ec44158af30f9e1aa40e58bf489470fcc22e8da4838b160425181c50b8d160602b8af28947015c5e586910cea1adc49e910b23662b721bcca7519c22b321b4c15520924d44800432398d633845a1405780ae0ec42f48056838b1884afc405797ea2f742518057038a0da423e858105920c8a1b4c58108fa0da20e2c05717ba128c0e286750d2217e4a6b845f246a) (ReplayFast.packedGroup 6 0x16741a48577127a0ce445f949d075a0cda099c349039a00bc20e80eb0bae11f43478d47157103ae0c294f31ac203ac06d8653242a08f4ab881fe805f285c5cb834908fa073424d86af083a00bc1b0813310561a6c07e8e4b177a2dd43c1845f05c24dac6aa8d5120123fe407f9464826710741a4822520324dac3f98132844b4ca42e188ef111a2dd48738ab882674e54a9f94f281934ca4b0691ac805f073420e83490936130c388802f0d6e0b8413a8bf90cea168c0648225030a18b42398c05224e1a3c32986b3127e250c45d886f05f604cc12280ff213a0e6a112c49b044a1ada13ad395044b21b455e402f89861c441a4847d04ea00bc3168473180a0894afc8406805f4ca42e188ef111a00ba13ad3952652170c47988eb0c72583461141918f6a06443bc41f38ebe09d43c541cd94de285c0e6849b0d5e1a6c0e68b9703e611f41a48c050d1e1b4455c8c5d08e62ffc3398b8d235a24fc4a4845f124223d45ba85dd03560af43848b408da319dc58b41cd839a285a366c6731845073624d820d0d5e071c5de847b0692073441585e90d9e03f460886ad180a1ee43e6868f085616f42df8bff0d0a54bc3c541cd869243dc47988eb19922f9c0d58c0b039a205c302c63517fd07360e68c0488570fb40d48605125a23d446b842a8aef167459c44078d1e46b20dac1b5087a101c24881bd0aee0f6a365c47f14f91a6e41593370bd10f46106880d093203f4608936b07a249c22bbc7e729250ac61b384832baa15da0c1c09f037a07fc0bc818305611a1e24494b2892f48cc24b467d8cb648b233dcfed29ca2e3a32dd1e10db24502116c1ad2a9a08b232ac36704de36440d6954c85d70924175464d82864daa1e8d41f07a1191609f936a8c874aa472187b68c2b00440078f1e8c230044aa8460982ba47da2fad4f71b72053a0d8c18b125606c22f8d42b010d17366d9922e8643542c19045c98cfa33ea2dbc3572715059e90a86550ca608fc11e8445021a059c15a418b8d32062a240c46305c212022bfc4110919156621e8cf48997122ca7f44c58c92263225ccff325823fba24bcc7329ca15d2243d4e1245111361f6844c89031e1c24342c18216027c0bdc17b03fd06ee24a848c8187447ca92868d018502fe07282b5058206ec05f444d8902252a217c78d1af1106624b918888032afc8094189811a006a0bdc17b0312006a087c35504a6106408743eb998230121f0c3e107d645e21f0ca2f07e2292a1dec47d068a0fac24f43b988e635840be83a99842089a0d9c34107ca0d9c0d943a38682022a190d42b06410e2e50e8a5f02ea29321c2d4932669095e41286a5234e2034105868328fe095c9568dbb0c110b162e5844d05890dfe3e7812284c711bc1314379aa9e10ba1b7c3ed068a23c433d4137826e1aca16bc3f505ad0cc61f482d785ae338208fc6f9023d08be418919d0ebe08ba15ec7d11b521d24397836d041a125cb3b42639056162a0e3c05517e9033e99c86d080db20ac3bf405580ae19d402a882b019e0e14036826318221ee460293370d1e2ef41f681a90b2a1acc49e893f1282233c4938911110e23dc894860503ca2e5c5ff864d0b7a05a423981c680db015406783851056098c37b806d10564cdc3478c110f7219d455c8bbd03520af423083ed2d0e2ffc3da847b127a24fc4a08949119e223444388f5077a34f463581e7093e0a3c0b48b750ef22cf2036cc110f7219d499b8ab9172e2ef423d806c864703fc463431788be11f469142e3809256f209bd49d1279033e5ee826300aa015c09b882b28e20f8c9be84910cea30142ca842108161a3c3598bbd019e25040d4888703ca05a49a6968f0ca604ec88840cf905651c41f186750b2a285c59e86b300f2250444380ce826f0154131859500ae30143478ab9026e20ac3bf82e2826f015455c8057180a1a3c131882b0cea30642368a172426168c35980c7167a250c4a0807910de221c09b842f067a56945de42e5a33a1d249c487ba85c719d4359893f111a239434d42d782de490213fc46b0b15098e02b8c0515e6069c33a859509122b0212fc367012109561988fb8842b124c3e8858b0816563a0e3c7b50751068e2ca8900831f0cfca55418b83521ef489440f98542062c0858c6104fe063c21e80df1842071ca5d40f182e62eda036c1a90345015607c806d00aa17ac5ba40558cea015c02a88f311d63b44602405580ae1bc40368055042a19d4602868f0d6a24f448b80f108fa2fa45cb825504b643dc5de425b8692285a12ac80d0fa213143dd8749271236a2078c0f126d61f4407f83a31b5108560368057042a19d434786b5127a442cb1e8af2842b1a4418b893d221605c20e2c5c92a7905c68d98af081e311d407280f081f31a4437f40998802534202acab900aa015c6028c25127e22346358b7480ab01b43788057180a05c407c8ab90cea1a3c35a894911ea24fc490888d127a02645ff87b500aa17c20b8c6750d1e1ad449f888d04a901561068055080a085471e40f98cea1a3c35a893d221658f44a488f5127e24844468a7b0bba026487d8ce1158a2bbc0b48ad10f6a1de2036cbdd0de205c403681c51062097408d80f90b461abc2db86cc845f57443c5872f14a10716378806d023605c433a85d70b461a3c359893d122e25cc3c1811b0bae1a3c8fc95a082e3))) (q (ReplayFast.packedGroup 6 0x5542b2814c80db01ac03642219e7a0882117c6dd0db21f820e4c1c914dd07ce0828998839307cc23581c91056162c01781f300ae0e9c0e38af3045e233455c81a7091219dc5608c1d113621242098be70c0a069c594857b177a08d4605422f874e17dc0e88af3142e04040d3878d022a3ce410cc7871815072602b81f3005e0ffc36a8673045e123c0e4821905ee0e5a117c4890daa307444f89930ce619dc1d3822f0bee32bc2178abc845f300c92a8bb6843311ac406822e83e7015c017821914de071c133882b15e60ec42448c1d1132442c44688ed17ba07cc55c846121f651540b48bff0f6a1de459e82e5077a2ef20f9caf309120ec40f9839084cf0e541338af30bf22ae21cac2670b6617f2133d0fd038d086602b802f14de101c0e3826710562bcc1d88489183a2264885888d11da2f749948b7515720c5c33b821907da16040608bbd0b22538c33e919c84cf099c33b83950b662a3425984891d8a58f2133c6d504cd101e5798a6f082a32bc1d88406882b2bcc24481c7195e101c0f98bdd07230e445de41f3905611cc10582e50e9241ac0f9919c880f122460e910b127a23b436a881717a217ac5b6426784ce3b444a488f52bfa2b720e4c16909121a3c2fb86d5034e191c64e84b507c61ee446d963b232d015e602862d03920ffc02b840688271a548d9859911b1015e02b88cd0d2a10548d9861f22162f9c49e859908261aca20ac6952c1a46cc885893d0d66166444a44138cee2ae2203c07d142e2dd434a91c3113222348738407195e2ae2203c59d08070ce429443ff805e2bca1fdc6930b3228321e8c5a309d50f06170833f29bd0e5e6068c02872b19dc53d433b82a652840ab424b8cee19cc53b41c9805e072460281fb10560ec48db950508f21884579824b177a0e5455c862d17fe1a5453783ed06750e5631683918d2a29bc1f681a518663274885816911da1f7418b8b7484972bcc125862d14c1092e41583b12a0a18848db8ba3067211e41cb859909bd0726602802f04962bcc31081c9067319cc5ff424b95ba12243108bcf0ce6092a19ac0e906390b062cc8ae484cf2b741a08ac88177117c66b40a1814202ea124c5a50d6508be3dd958b0e9208bc331802082a303fc0a84245887a329a100cc530f7a263c4248200839b49c40db86ad26d62034106825d106246c48d286390b821a2c9e7417f87224e2a07cc0f9049205fc11d938f029d057e41894ac818f08342568475012e447ca1095330a32142c11084591b524aa40af40c5818e03145a2417ba43613a4a06402f805e2e5a0b3c59d1375056ea98966e8127099c9ec934a8107020ca40815a80db0bd49b78da8805f01b401783a717b901b6017806d048a059c605848b0d2605ec0cf84912276024c2098357067a105423584af105631bc31c81cd10320b044c789911092230c67f8335176905ee248913b082a4d2c085810d027e05ea19acb6b0f0e154c59a42c18d26122c40c8991118631445dc8b3704de0cd419b843701fe0e541e041cd81261c142458693092244ec049841306ae105423584af105631bc628881b1322230c5dc8b370aa62dc20b3cbdf02ce16640e641678c5a059c551867717b20ec450642018cee080c2df82010af21802122c06d048a302c50b849129f220ac0d54245805e16ea0e6c6411789062e6298ba480db00bc160818b039a01b455c81cd048a233419c4245919a071c12241cd94c2071c0548aa283170b04017818b10561dfc01782c10762062e0c581cd035628020e6cbdf031711ac0c58a7114420fec4d28693180a0f442cb81cd14190f4665794eb21fa0f446718ced14861bac51f418b88d6071c1ff8403195e0b3ca758c0507a24a040d5898f10922ef40c58a1088070ffc0d589ba87ff071c20b84911576261c8a8833d018228642ce866487f70b3c02b43d189220ffca16951c859f1a249a682cf044d0b06160882b0efe0ec21b7c66b1c1d0b0633b869718150af623e8406837f11dc1e840bf837e32d425681790cae02fa017c02f172d07ee3168056812712541b69525080606f424682a1058100be01783fb01264dac938810b242a10740fd91bd0fe61f9460841fba4e24dac0859215012a44e4725849b083a256c887835d1d762cf2049c0c9012643f455c82bd01d2126423e846103f610ac41580fd182223745378bbd180a1cac3dc81a90b0a0dbc2b68b3c885729bc230867708fa2ef460283ed0e1507ee15e862114de1abc24d86cf08fa2ef40fd8bfe8127024c064c1c714dd024e356847d0936083435780a92652024c41586cf0d3603f46088a6f177a30142598ab90f720fb40d4868f08565a1c2de8bff0d0a56b2049c0a90986024c23e8577156e1a3c064828d1571024e261847d05924ca4310960d012615de1a08a8a898712cc348847d0da112ce1a08b7481b316ac08682b501b212ca217cbbd18a62ad2203c3410da10fee24d83b109361abc41b842f18150ce60e38a7084eb15f459442458d26288c2398caf16c657e43778a6a82cf449ca7980df01aa059a112c677152d07362d18a68830b17fc82141338f7a314c4958cfe81d749c40db936b100a1ab4406820d0d1218e43d480bd0cde174437086e30f8e0fea017cb97142e0734017841d01d6175c24d86af026620ac4168c0b0d362ae407e8c11177a19dc3c187b9020a) (q (ReplayFast.packedGroup 6 0x23d4abe853d176d06f615e84110cee54940de86b5127e223487d816903fe027c04a84c503750c562ca8ae885fb0da428f42ef97a6141c5e342cf86ae107c8ae844718750af655c808321fa0af41e68bf4857b2ae404180bf15e508b6242822c849319cc12442afa8760c82125c69f0629085665783968403120c1e041c780020ff20e0c46f059d06d623685b6831f07641ca405786f6015a02ac54100a905fe0ec81c6823f146c6db402d805a047a099c621180902260448fec810718e40998b6b031e19cc099808302fe254c0da843313c906d6099818f02fe020c4a988cd16ca14345bb417f8266063c1008a8b08ca05fa0c7c1b5026704cc5ff417f8ce605d40bf41338266092c339963f142d06261b38bbc83071a54b29957c82ff1a541c841338c5a020c0c189530106060c1258695040a05fc23181890cea302c6028bff100e04cc2df8bbd06a22c7459e833d048e063c28881b38c822f9a0c7c2e1127a24fc47088bb05fa15140c741898306020c4668bf48307092c0bf86952c1a06cc55c40d38fa2467410a83d903824a2a041c08317b9030e33a9682810718b432080c316e6030c0c4808304022d840e492350d2a034c33a847f040a167c8368923033e0f8c0c18b530fa2002c1ee85ff0bf631fc6b1891e830719d40e4923503062dda041c0c301062d9a0c4c1b5018718e40614179977a0e8c5cb40c38496020cafc845f068248c2041cbdd0c7205e404180c30466062449e910b24b62b2a119c4c32d0506263668ac6818705e406189e482f3092c1578a1701872f740618b63087e116c3e181792bba039c0c386890106092c34a847f057a130c0c480ff0466147c885859111da129419e80a102ae0234a668118857b2d8c21f845b0f8605e4aee80e7030e11fc34a8339031203fc119910b11da17aa0c4d33b0312006c2c8808d235e0cf40a6424b81062bca0c4d33b0312053a118c67507a106d60418ac88307582cb42832b1531030e31c80c281d7122408485990a3d034e1f28230818703ac25d808315ba1a5435a893f111a060c06180d283072a8c075c17f03061a54075867703671ad449f888d2afa2ffa0c1c17f0106092c0c18537127e252444688f52afa17ac5634183810629e20bfc1c9172d03ae559845d0aee48c2069c1c91709030eabe8bce810718e404140a5977e0fec5d6408397fe02944028c050d1e020c052927126d619cc061819f01fe12045fa40c384e203aa052c0c303560292061c0c31801029606180a51421030e60580a5142e16743498673141902965ff808301a6301404180a50d2209c406186730d2209c46058c53132623ac358859517e9030e3398bb10b2a28345e040a5a23e0a8424a84110ca6060c246843d06e60ea2041c0a516da020c0528a112a2e2ac2052c62d014a12643568083018606d4602868f102e24f449f8927111a55f40d9817e836b030c5518673014a12643568083047e30140cf81b4840307245a340c3980a205c4a488f5018600bc22e85c2836708fc0cf82ee8187020c50a8817127e22340e489bd2afa27c2052c0a5018606cca8b8b6a8367030c0418a108187020c33980a5018600bcabe888d127e205c6028c6f184628020bfc1c913d6546c5a140c3814a19cc041802f2afa223449f8c43005e55f4446893f02ea19cc611849b08fa28146a540a581062af42988a8c8107029404180a5018620145fd817f018602945e7802f227211f43478bb507ca072a0bfcab10187029455c8083005e55f444688ef2272201449f88170aa62f52052c02f0ada19dc23280a5223e54940de84950d1a030c20486b5127e223410b816903fe027c09f817e818715b406186770d2d030e052911f0d1a15b42b28b6f057a2f4a052c56d040600bc2b280a518de30040618bb304022da2061c5650ada300433b80c307f22fb2061c5650ada02942b6867701850296101802f036602941e28bd2814b548423c802f014a14641f285788a331a4ca908479039502965b78341014906ce017820303662f4c28c8b568367080c2b78bfd176606cc5b4456f980215bc2bcc32f169915be62990ff0a7915b65588565957200bcabe888d127e333a2a9c53d0bd62d3a298cced137912062ca85330d6224f448b89270b1a4a6467f43f98d1e1bba100c6491a1d06d60b3868f0aa5020e938936b0216485404a91391c9607242118831292a020c59e40c38406080460083f916d60b843c380c3067a0cfc0da8b3487f330046378481005d08060178c6f0402447c32983f9181513161b982b487f31a441fc85bf18090fe629892808403302c348820304022ee45b884c507f108061008bbc89032dac5da848117f514c60ba898d13262234490952911d64d5c2ed85310d62030425b85910add154e358893d124e0bbe1778cfe878b0f146874519979a12045cf43c596ae19245cf418b83160fe2099c1ad026507260e4837b07fd07261bd81c90a3219c41e2451986f607241e286392c1913ae338960c86df19b41b744398872368a26fcbf3142d130e3398b6c886f18b4602443388662dda118c1ad046110be85e85ff218d10ae3398a6c883b18845ff437986f2349a20ac5991649104e35d8788880f476caf343978d121e046cb439586f607221c8d519042d0bde3fa83a085cb0d345804267ac3a389a096c1dd0259096612c933e846b) (ReplayFast.packedGroup 6 0x344444c8489040a0624aea41b996ea2bcc21c8ab8836f01740e741b582d2122464e418380ae285a0bcc3531b0d033e5148ad906ce02460d48ac5019e024209bc1150d2230140bf81f31452470c44c81d114b612241028367035a04dc65895d5145502fe6c7916907ca06e405f415189c6153c3708526817f1174aab408da46639ec111405782f220aca4980bf011a015a05fc179167a02fc4668ab902a229bc2e7888b2216233c0da8bbd0306549c12741b5830605e46938af309221aac98d825e830702346024179811a05e402bc057172d05e6357808d180a1b3c57985e9105646dc5de815114de1aa420e4151811a10da05fc08d03f63012052d15319fd02360468395172e02fc55c8677011a29bc0bf8395014a1a3c41585cf02de03bc4728883111e1644579888718321244a498b3d2bd60fd416b81e9033e01c49a5810d177a102c2c582450ed1034e0698bbc81df19dc16040d3872a054433b80d3026e2bca069ca3711062b0a046c0bf014a20ac0698fc1292a102421e81bb04fe2e5c5798ab9167a123c0da80ef033e0f5c1ed947d194e02343f5906481df12240c181fe81a7034c41580a5292a03bc017882b29460d5ca4a80bf167a2ae4579863917fe2ef42448677035a3644a358ac1113a226c3de88c310922ddc13a820081df03bc59e8af3026e2ef2077c423071e2cf48c18bbc81a70294249882b292a108c257843d01a6029441580ef1056124ca7c949515e62e5c5de81371679054654a8a83177a04dc53c40ef892653e4a4a85f70d5e44e460c8c1101fa392c9b5927101de36c4a51842325ba04fc0db86db039a099406c8769082903be24994f9292a17dc3579139183200bc60880fd1c964dac93886391b620ac4a51842325ba042c09f813b028606dc32186db039a0ab42b882650cf6036402183bf04f256dc59240eba4a21a1a052c0bf0d5e2ae433b80a5072a29bc5cb82c111062ef434d8af2814b02fc55c86af01d61a6c57991b3221624f433b868f014a1aca075c0ef15e62ef46c8910b11da22644468151017e2ae433b8bdd08c243ecb1180c1077a18e4075413787ce0bd2077c1510d5e17a4415802f0d5a304407e936b24e21264a1087cd23c2042c0cf81b7003603fc35785e9105603f43c18c110f720dec05f8ab90cee2f745de8d8f026e0af419e859101de2fd20a8c0bf0d5e17a4415817916ea05448ce878315e621145ee4151817e20ac35785e902f22bcc55c8677177a364444c888d0ad6030488588ed035a12140eb8b752abe080c560859117ba0ef411a81511679075e5ba80bf10561abc2f4817915e60cf40eb919d0f06210a0ffc63917fd075e41580bf0d5e17a40bc835d177a2bcc55c955f0cee364444c888d042e05a42b580c1221624f404f84250d1e17dc359859103ad029632080a483af053c0eb81fe85eb122432a42ef87160b3c250423b89ca4f44033823a859f05bc0b98a9e858306a419842bd8b2a04de347813685630bd460842359b22442c476889d1186227c0d6847f06820b8418b85c70666193c1d784b482f305e401741bfa68213940d1c067029905e61bd81be817f1a3c35780bf072a05e446685e914de068c1468af3034e2f745cb823507e611740b486cb0fba12ca0d1c0bf02f2233453786af0bd20e5434785f71056068c57981a717fe2e5c0b9823597ba327c5cb41a3a4e24cdc3e18db3243505e606480bf905602fc1d8846f0d423f04a4a82cf084611142488b3d2ab22bcc1028c0b177a2e5c5ba88070f7a06b41f382b0817f20ac05f8271272a43f457981a316ea05e417084b3107a46720d1c0bf119a2f7205fc95317ea1a3c5ee847d1056165429981a315e602fc5ba84b305c203f49b587830645068e33a81a28437072c0178da71571072e0878a6e81f32d8c21d87c301ce03e20dec1092c05062e0878a2682eb1ab420c41538192043e04182bd0cee02541ab846d084612ac23c810f01d205d40c5859102a603fcaad418b810602541ab846d06d6108c255818b036a027c6dc82bd02ea11e433b851f0f1a2bda0c5c2bd02ea020c04a835708da108c2558447021e03a418f84790cee08d40ab80ff0bcd05d6041809506ae11b4a5a8af2821f1904087809501060d5c2368423095611e435781b5057a19dc2d88be305f9043e041809506ae0dac236878d296a18ac32086af062a16c482440a58b322f9a04ac2bd012a190405240eb82d22ffc59e8175021e2e5a052c67701d62f9a04ac095067a029456e869103160af433b847d297902965ee8095005e02949b59271227203fc0cf8639057a11940418355067a11f46a584a502ea23b459a830f1769029615e8095005e119419e847d1a9612940ba88ed1312028431b80a481434a04600409581420254579418b8c820b0204ac08326d649c489c810b021a06dc90a94d317ba02540ab8591005e0af433b8639064212a2050c0a115ba028415e867708fa18ac8578af48143020c0c580e9014202945ef82bd0cee0fec5e2418b857a062c56e86770c562bd418a8a988317190431686af0b622f8c34880a5037a0af433b91191312062c5ef41bd857a00bc2328677092a549431c80ff0d620bbc49f8175111a086c0608157013e0254262857e814b00bc15e81bd08fa19dc34881cb07ca02920dec69103790cae2458483174d0c8649f8949111a))))) (q (q (q (ReplayFast.packedGroup 6 0x43c1ca807d159e0244041869300fa0034036809500522b7204ac78709450246036807d001a062a041c07d00822bd203ec00d181a0034036810f072a020c03e809100822e62048ccd10b9d020e04180411575020e0068c0d00da00a4006810f072a0104041804117bd020e03e8b99001a122434a845d07e606f203ec00d021e010453840798082302a02bc35f202901060068057021e0e540208b9680af01040178079031e2b3c02b804100f2063c048800d0d2a01f45c38cd713e101e6020802f15e60104048847d001a1a5403c85d700fa285c26c8cd7069234440808231085a227488588c311da24f4199881704da1d2404190fd1571020e00684d9155e2fbc5d881910a962cba03ec091008200344f884d904622a5c87e8b9280f31a5400681c9010628f405d899e808302440208079001a19dc23e8cfa80f329bc04880410cee00340418057012a11742eb868f001a285c12d847d0869010655c80410c4230140068091008201e40a9807d051a25d45794041812201f41f9800d00f2054c087837b012e1ab424c92710f8650843c0921b02ba00d402080432982028c60287c324e20574356849928424dac87e80cd1a4a196cb3880d90c9a4bfc3ff82d512b6066c3b48b26814700340a987c302d249c40ae819f0d5a1264a1090fd021e17dc0e981e502ea221c32d89412ce2164435c4097812201f41f9845d06722bcc34a800d08fe248a03ec00d039601e603e8091142e01e41f9800d16ea0d34148842880f301e404b8a6e80fb01e404b90fd019101e603c807d001a020c5798091001a29bc4ba813280fb43f40488af3142e00340618bf480f301e403e8091142e2bcc00682330da6137a03ccc050122028c579800d01061a3c22e897508fe01e421591ac814743f404895f9001a2bccb418a16812f1264356837b101a003406380828123015c5ee408b82c2066203cc9a5069a2912039c599156a187c555405780ae07641ca807300f200bc0bf88cd044a33045ca800d0daa2b3a03cc05702fe01cc46680790116330455a408b801a015c0bf8073119a07641ca816f10623304045933724e217347bd408b9982015c2e7888b221605c403cc00d00ae369c0bf8073119a2ae2039c3eb0926003402b817f00da1ab4166802f1b4e059c41893372a1e1ae454d87b9127a0d9c1f4848303522142036c00d15e6285c2448d3080af29bca578056805300340144057801a020c5374029919a054a006c029001a0ffa014c02900ae285c1ca863909d60eea014cb97001b003401483b080b305cc558402980b220ac537817f00da00a4210947115e61a540398b750fba05e40b4967d177901ce02b8a170b3a01b44158029084251c45798057142e0d0c34a805914de04d403d8be70c6a100a014c06d00ae0164537817f105600a4579937d21fa0d7a014c05914de2cf41fa806d00ae05fc34a802916ea175c3ee81a7036900a602b8a170b3a01b4237805914de2cf402b8a1706961a5403c802908162ef4081946880530dec537817f0d120ba40148b3d048e0fd402b8a1700f23acca0a805b1ea101b602b8a17157220ac02c8a6f00e62cf4909806c80e7173c447888702de015c0f68a1680b3015c4158a1708460164649947117fe2bcc34a8d11221624f412481b280b320ac55c8057142e108c02c944908da01b64368b7480b32bcc34a8057142e470c02c8898805348cc73d8228803f03cc9ee400d80ae003435780290d9e30144158c110f724cdc00f8a6f142e01b41a481f9177901b6357800d003e29bc02b80290d9e30144158c110f724cdc50b8ba306ce06a41f48483014a33cc5e788d5111258ac31a8bc4805300345798057003e29bc0648a171a22226444685cf157243f45ba8361022a1d3a00fc37b101a00a400f86ad1056304424c933700da083423a9421095a025c285406d801a2ae4287882b003e4cdc5de8057142e2f741a4847b07ca127c4778059911a55f40ff401f801a2bcc02b80290bae1a3c0ec8a1710562f7422e847d06920944688810101160fc444e8bbd1186212c8ce87830b3a333466a8337026a163c93d8073003e47c2014c00d0052015c41580fd0f0630443dc933716ea285c5de8bdd069a167405f402995e600a45de800d16ea015c50b882b038a016460284e10f0604a202cc00d01162f72014c00d105646743c18af316ea015c0e28842801b00344158091266e097466080ef18090036415809118221ee499b80fd0d5a3304249837b00ae1abc211815f180a597c057846d24e24daca108e4b0506196c0cf806d250a54c40898db101621d4c36d826b014616e42f99001208e3fb480f90371e2a1bd490e83810052016439088a3001a20ec1be83830b8a218c3ca409181a606e45de8cc112a6074406788c1180a060c249836700ae20ac9c08105022a04dc0488a26826f06b409b8f3104de28da09bc379167904a668881010912121a067c1b900ae060c0698953198230145de818908420d7c1f1836703a20dec09b8115020a033c344822d035a525c79987b92a1e04a432f865b092e3cdc79782f3050a2c020c4ccc103a204540828189144e06a44074189835a3cd465883e9031229120dcc26301a706e402b85d7118220ac0dd95df01a506ee0c18ab915e619dc02b86410be614a2077cab914de03bc5de41b9998230140dc81828313) (q (ReplayFast.packedGroup 6 0x52dc023835505d2046c0509049017e02960a2813f014902fe3c68355008e52dc001809d014240c48248ea709fa18ec5f340a187c61e340a581430b5e02848bb8167017e18c43138f77146a048205fc277146a101430e85d4814335d46b992f30482111c083880120a602c459e409d80061e34818818b05d23ee405f9025013a02840a19344817f046c0ef8ea70296051409f9049014b3c6c7a6802b0a9202cc068886911fa4cac829939b014902863c68fb9000640c40c594b7008e02740a585af1d4e20040ba905309fe18c43138197080a2b8a04ec78d000640c482488010c76414c04bc4fb17cd024628b9340808b1e1c5ef40038c7618c4001401d852a04dc810901d09ea2b8a001c01d0006051401c84d3021e49648ea8701008e0d5405594b72ad2503c0308c89027e062c1ab86270ffe1d1c8f1804502a2028409a8f7c808b0f7c04b8b268007024400e8003031652dc02383550c62503c02280e90d0204cc0a787fb0c22135ca6486d925ea0e9408c94372ad21ffc8f1819f07be06aa048c01d00060d54931863b01221b0c318804501d2053c308809d29924bd2048c35524c60074001863102660116269943b0c2900762d785ad22fe052c1aa863109a2134c08b80908007011c35380030292050c2d685af25e608f4120917f088e062424a82af264e18746d94003803a1a9c3188003008a0d5431d819b1002134426980918db2003c13e817e803b000c022863101221c1c00e80d70216062497940918c76134200ec04506aa1b64380801d054205dc13e803900473abc59e401d8e0e01143538047003a03840c4823f0c4e36ca00ec631000618ec2694003808a1a9c0c594b706aa0ba408d854101d233740cd87fb029e042c086801d0dce1b647218775099a132426783a504fa06240bb8ca31cae08fc3ff80bf01223abc1ef818100063d9c6b880231ce500763408897003903be2f68608803b03a41aa86a70336053c0868cdd0ff620ac2a08045041a062ca5b82e90f1a189c318863b0ffe1fcc02984d709ca004c00e8043074203bc05f8305086217443d092431d5e0f7c0d58311046e11620d5cf671ee611a473f8f69012e1942077c0ef03030f7c7b38f731052229c0c0895d1b3e3e620c0c6e9114e45ec4ae89511b3e48ac27a8f9e808b1a9c106835500020c2c18083090e1e01149d6819b029e042c08682b52bf608dc0c08d08833f053ca1b8eae833704fc931823c83330f8452a8a4c8323513c8f5814e831f18c431d91d50c2a135a0c5c04714dd0286847828b0141062621d92b68307305c927412f825e15842c38b1282ff340459e417b9972031a0bccfb703b63dca0bacfb903b63dda0b8ce811d0a13ec74341678a6a20043d6415f962a2f741f68a8508c22b0c3658b3682a70c2c18685f082a30fdc5ee41379f5e52449da4135870e2e5a099c5ad01d233740a78611021d04be2b0812f09fa13bc775412f9dc613dc8694129856a4d12092c657269d043e3408b07245a197ca6541078042539a082c4e30a9e1cb4091405980b22e5a081c46f062503f606c838481f320d43bf40ef8ed24ebc83240d98db224d2069cfa51fc2433a067c4691d1207847af40cda2d6104a064c1a703522b5a063cce9186e076c68b40c388c60b8419f824707120bea05fd0231d4a07847ba40bb996e0102058d005052e3a9a03ac43d27bd00361449005050602c403a852120b2003481840b58a4a474a058c0b1050601d43fa905920ba02d475393bd12f61fb4a968ff31eee40c478d85d9070e0be426d40b59002409414f80771fe5003627e800c816340540589053016a3a9c1528801204902d6058905305061fd482e807520b2405402f93bd12f61fb47f98f7720620bcc14c85d9070e186481285470a9a07f48248c451e3502c680a82a9053a0a9c7538ff3204a07f4083407580ea32ec4009015204a0a641528ff3277a3a9a03ac729024a412427685150a4214b481e90311d4e00940589015025e01d2058c52d1d4e148481884ed10021fd43f5902520ba002c14f87931fe65a346278f7680eb1bf414d82a51fe640942be880900ea3d347bb8fb91bf6076c104800a814b15f481e400d801a169a051c00d15fd028684a907d050e432a04bcf711ee613d47b74095abea0fbc4fa409388c24b84a2a40918fe651e41d0407d8e061cca03cc6831ac101ce3408b0a80db158ca1d405789c61c9c0a84055a68a08fc21d8dee808f18fc020c00d181100be1708d8c80532f6c006c00d00f206ac0488079005200bc006804700aa01040368095001a4a044c988eb00e61ae2020c041012201e43498029005e003402b85cf111622344c4893f171a028202bc693001a4a044c988eb171a2ac202ac0a3008f00a404b849100821e3404881d900aa05fc03c848b005e0dec0068689038243f4466846f269a453c03e87871ca624c490580dd0ba6347407680931326011c7538c4111d640c435c85910b32579460d8ff305060a6c02b406d80da00a2051c09100f2122c014802f001a26ec3c385cf109a347204bc0410f1a01e400686af106e35e2048c079001a06ac537800d021e285a041c2eb01f101f6248868908de45449a6893102f501b6006821a805301f4006806d021e0e5456780290122020c245807d008200343158d1d131a34cc53c4095816a173a014c06d001a) (ReplayFast.packedGroup 6 0x50ec84484e5013604bc1108106804701040ce863f000618c4313863b06b2053c0438c8f09a2134c08b86d9001e184413e967f1b66102c0114087808218ec0ce88350c4e000c3be814f010e18fc537863115e61dfc0868106810f2fd4318822b0c22134c04340fd81b203f4a648224831f1a042d6915b0ae61c1c0c742298fea099a104cbb914b22efc56b81a704110896271812e8447200c1178e26844320d420b87f52cb5086e0208c050c76085e02086a715e658f444d8849034e1a640b786030b7e526a10ac6310c765322104c68729c2132a079cc1701e60f1a102cc8f26ca315c8ad420380f63a22100d537122636e409741ff8ed2244c83241fb839a072486f41f996360d1c50b41f78a062f9a0f9c50517cd07be27f8be683db16845f341e98b262f9a0f2c4fd17cd076627c8be683af13dc5f341cd89ea2f9a0e5c4f317cd07262788be6838f13bc5f341878a022f9a0afc36d02bd02c600b80b0809301241c5410582660412041c187010503be0f780ee8383000c19a41bd88fa0caa0ddc617098d02d638080b483730fdc0dac3f307da2c0a0ccc3e1033228c2051c341068a028a04ec1b5013a3cec1d68f5a813b0ebc04e41b59eaa3d5a0d9c35d00060d8a0d6c63b008106ae31886c10d7a506a0d0c0bb0c4e040c0e8419f9a262cda03dc07b17cd066e2cd8be682431a0402040c5818a04820c8c3f3172d060602e938f25fa073a05ec55d0a7e02f40a640ab8026005c0554025804a2f9a0bfc62b034e3142083c1970056041a0bacadd034e2f52083cbe7020e47cc67e412b97ce04ac81a41718e0e47520b7c4dd17cd01260ec8048804b0094a848ed509ee42ca0b3cc8f2c89057e202964480ff01fc5f3409b8136382c097c52f025e2f9a0a9cf5d008105460998c04829720d402040279e82009c7d641378c620102099c627008104b63528833160d04864d891631525031606289ec802b138c37086df0029041e0b881071f1e14047c8410789fe13f47ce401589ca005400b8d44819f11a409680ce81d73dbc79585891eed025604a89d281af0fbc5bd40d195023d9205fcf651ec615f479440b38c520102058c01908e60854b1782208013094c00440a58212132c6c688c50f72227c07540a1a4e2018c9b5409d876e3cd2049c0bd0bc500a605d8028810b3ecc0ed8f6e80b318c4269404f972e2b0c1238ac8809b15441bb81ce80930bbc1678a8e80572e5c0b78058804f1a0c0fb8df2804b42d485e84f31db100767c781dd1fa50036238831d058a0c62004c47106e21ec41ce400782122b0a001c04100061e0c0048207000e000c0c594b706ae0cf402283f708fa18c430680930acd0026003800303160d5c00480450c5611f41fb863b0c4e262c628807f034e508c60e4009800e000c3c1818b008e0d541ab86a5105e10641bf81230c76009c08280090d8205443f587ef0039002644b814b0fd61fbc9da400780060d540038783040e0cb2003c35500060cb40018783031652dc1aa8357067a1a9420c837f02bd000e004800306aa001c006802b004a414c3f58122804b16441aa8e43004a4a5c8c9886120a100ae818902d1c86009631d92c0801b00240038591101a000c1aa82e902361ce401584fb0dda01240278ea7001a2c94317852f2a6e40140268c912b7a15040a98ff2801b35cc2c8835502363a9c0588025001a0aac7f9902506160c0418483c30be9012627d83550c762c942c880491c864a5c8c98bf514ca151c1858ea505463fc2024ce430006051405f929717e900ae0048007000640c431d880d00060d5402480851d3a00ac59240859c8616440a2813f0c8a02fc7a2809d277e281c2be90288093140427a8e9d260240a2003c0090d4a20340018355000e3574818902b1c86052c2d792c11d3a40b40158b250a6a1b1c99086070d8254bc0d0402b9aba0a8c15582971fd2406c0838ffc800f000c05080490c76390c1aa800725824112003c00709fe13c47509301206d001e721835505d2046c0528f15032200ac80080bf1a3623f4481886910ba034400380b31e9204fc7508297010902fe2a09193010d0296174811b028a0c2c09d8ea11fda3d2415182e2809316b45fa80a10b5a16bc004864d101a390c954814b06aa4b0408d8047296e062c0a481430092029405f8b2505460aac14b80d71e1231dc7858f0f020f0c04184899c81af16bc2a1824b15c902fe72183552582050c0a4814b1cea39e404e854d1d4a0c34af68d011649029627f8539186e4c8439696930eba1b92024d2c11d463c5c7a58049014a14e2024d2c11d460124174809d0a9a414418695ed09723404ade40a5a6424bfcb5b861d2ad205e2050c0090d4a046c824814b0292050c2d685af0c9a3a9c78d8f4d014213fc82987eb0d8e2082050c04905d202742a69059061a3fccade82890546401465d9052813b0424570400d801a0a8c82940738b5a01ca027c14b014a4122004c78d00060d54174811b206235cc04e80a1204a013c824814b028616bc7538f4d2d6e012481e84f300124014a738069079e0f4c8cd81c720ca02fa027d0251ae60d54174811b014a3a9c27e8009200a54dca738069079e0f4c8cd903d038e419402780bfab7a3fca004c02505d2013414980852b7a21547f9915906160c3478d800920b1029608d80a481430274001878d2062))) (q (ReplayFast.packedGroup 6 0x35e2138e9b011b06e406b4029811a29bc0148a170082039491980df000602ec0f580b700e2109c0da9008814707540204029942e028c038808d01ca48cc014816b04d609020b5c08d01ca028c03880df005202dc91980bb084e07fc06a82670d061a9c53784a705da09bc9a2812902d61704196804e84df1a0c13684a6814702345378a1701ca07ac014c0a3005107ae072923301be02ec34180b703d6109c74d81b583fe06d406b408d84de023450b426f8082224c046805b14de02ec09683650df63a62046c041296e1a0c3be808d000633e4a5b8b7483d70474120934503d6129a136c631243509ae06f80b7027a53dc0f887fd1679099e341844b0886328c25340558d061a9c02a4265a1363b240ec909e812751ec221843b0d4e1a0c638929f041a328c049898284c71b1c02042318ff604ba02dc05b00ba18f4a02929e80b71a9c9a2823f00b610eca0a41d5a96e285a069c0bb084e0e4c4008eb0813f1a0497a401980820064118852b04c6027c1698a6f0ff6098c391921103aa4aa43c5875d0266000c6b781ab01a610045ee42638e46098a00cc2310a561c8c020801904c71d44a4793170fd606c200cc231008207542d681411ade027c31386bd0d82060400c81652d29097e3b98040847716b402042318a260294116d02f20a2072481d421b8006055a0f6c1ed17e9085e73b81cb1e4500860108ef6837b06f485142138462438a104cc172549008601090dc840f20542af41bd9d9e072c85341b19c862f920c8ce9d03ae40a2001c133000630120a4ce9d012e3a8a0a2ce87039a3a0a0a1c1450286079404b8eda828b42d476c81ef2185050e76a8187216d042e0f2902c81533f6c0f28fd48043072c0f290e8800f1a0c1dc40038bee062c0018041067a0084003810b04be302c054963d16ea1a0c95e910b08be052447696171056086c36440a9815200840c5800304be2ae4b1e8b75113222346358bf4815301040018007021602a40c58021067a18ec12f963d2652442c476961710562c1c10b8c0a81b318ec06c413f808204fc36c863b1b7a135a09fc63b09c503662b8915b01b2130429d84e3045a1b9209dc80105ed042e12f8003000e04ec0c580410ee604dc010833d021504ee0208683257a052444b410bac7a2264446932915721b2ca2a83ed176d001e0c58021000e000c19e8bdd246a0644365402180422bca082c1cb1fad032e06581c703ae3b9a065cef103ca4362043cead206a072c82140218082008431f8a6e8043032c0108bf5010e0cf4082825f08fa17bc63340cb80422fd404380410006549c24a8b7525e6032c0a1813f027618ec11d8f131e2a075c73a4021810e084c02086a7041a001c001833d0d0216b4583882b020a225c31d86270c621fec3ff87f30c7e06cc0298a6f028a1254979823f047604fc09d810b025e05dca07943f05b611dc192802106de1d6c2b9414588ce06f40a28ba3008a2f3c5ea81b117bd051625288ef111a51541978c00820b000c5ba408780062dd402086a7041a06b404386810b5a2c1c4158053020a081c3e180a901ce5adc1cc8583041259c429d83b4820b01043538087160e20ac0828007067a189c31f8aa3157629bc55a845f089a008c5de80ff2575021e0d68ab900821a9c341808703e2081c31887fb07665adc097813f028a31c2082c0410c9a041211cc1d91d410826103804116c61f0c05482630481081e02093451a6e04ec11c41058c8a49c4103863b02661dcc082895b0c7e390c6d9820884c704fc1cc812e84bf001c5ee419f833e3a8212ec43b232d096e81a904f038e410a129d43b1952055a128c791258e2942119c23304a240b40e3903884a3025c0e69028849f072c76e424ba03a406c0e490208493430c85a81c9217909168e08802846f02b46f14235a14a42ac0e58ed2846740dc81581c9208908c677e81cb21dd08b637e812e845705bc806422587023e82111c07b1d4108863ff81f08433200474d4209825e18c426b4205a03a407c0eb8e9a81af066406b8b0d07d22c1206bca5501ad080677281c71ddd07e687090ed03963bea068c0b901a1067e82281ef2055053e16e82df18fe503c071c0e31d3a3a8c0e48e9e80eb00cc01b8074825b046c1a481f8821b04341a7834b16b104361728b1a820f3a2407ec5ff1d3d038e071902d039640e2071c1d903de40a2068c5570a7d030e141956b1d6102962d78040813b003c26b409ba68230c40aa408780821a0c3538149028631c2027d0251d4e077c7dc40238d3a0b9a003c3590082000c19e88350c760674313863f024a18c45ba800719ba04b4102818f028a038c07e9365223a135c36c870100462e5c20b965a80470b8441a8023091e102c2c5843d20ca2b0c0528b3e80471e34170820904f6013c123826f043241ba003c003008206743138b75106a18c431f863b06b229bc01181f108de51ec465825702062ef406a83b30342030409d814502d208040038b9706ce0fa4061804f9586067c59f400782062ef43418257119611bc41a84171b2e536c03784452472593c111809d287a3abc00340238082067431f8a6f17ea000c3138b75106a18c431d83590046051409f80ab030232a464b94b9009e11ac20b94432ab9013e9d38b9700561d1c068804f048e2762011c041033a18fc53786310c4e18ec1ac80030046) (q (ReplayFast.packedGroup 6 0x4dc2e840e1a55208c2047c137026619a433381ab23de033a01ec5e125bd006e001828f011e1d8c001828f011e006c070803d1aa635241798b74803704dc10f8003051e11042298211041608ec07d831b041e006c0a3804714de0654063817b00d2098413482918892113c10681330fd656640e84261900211042279580843f000c147844108a60844105823b01f60c6c1078457051a1c0c130870d0522087c023817b814a0a3c146814702f6038a148c0d510bd0a3611d80a500064c74a1d917f007e4a3436d815d01a2059c2ef828d051f19bc000c44300010a36105844108a6550418d908885133ed41448fb285171b1456a4289838e3ec2143d051208e073481d417b82f629ba0e1c49503860bc20fdc1fb050e025c0e390f2850f43540e690e484eb09d47ce42859fa209f60e68fd484f33a4474680971d2507ee87a81fb21d5019e10681b500ce30c491f940684ef17943be95b100fa0b4428442759f2a07247c74193800620e40c9815484e357042479106800b40a481e900d1fd6407481d87550009089613c822484df066c50b426d8242084489b40cb979e1b145fa40418196010204fc09f008106c60d8804081b303640204215842a01020c7c18f008106860d080408303060402041ab83560102135d15b0081099e9b2804084af4844020405980b2010207cc0f90081094635180408207040c020412982520102087c10f008104960928040849f34dc020407980f20102039c0730081091e1d980408483095c02040b7816e0102091c123008108d644b804083e307c4020423197ca01020bbc177008108a6a2e8040844f2094020422199460102109ccdd008107fe583804083eb232c02041edacfe01020f5cc9700810756a3d804083a751fc02041b9a5e601020cec19d008106d69a2804083474bb40204199a53e01020c6c241008105f68d3804082d71afc02041678d7a01020aec67f0081055e3538040826320bc020411b8d920102089c6c1008104363418040820307a45fa40ed83921b5a05ec7590179033602086810e46033206ac6330081012e8288f170a9a40b2003c8b30ae100060208001000e18fc318819714de00ac67540018082001c363800108aa1984228863f0c4e18c431d8d392ad2012c0018b0727fe139406a8c4506321df462a8b7481ab357c61c81cb1ac9012e020863f0c6255a431d95d3142e29bc03d8c38800f010406a950114de0104a808659094e05f431381010c76089c01d8c0501da2bcc00381a71a3201043138001089611440348a3503a2012c307410180821984225838d047e50840e940ed942e2bcc03d80ed254a30e206ac0410c62010431d80d481db069c68c40d580821964253804709d2189c27280410cb2089c036844b094e00ec36380d5008e486c27495d301da12c405dc0bb142d03b607188110896114433387eb10024c941ed808d01d903560208659044e129c01d8b6301aa051c2d793ff04ce189c579863f0c62301453784e92436069c2728c351a5e072c695408b8cde178c04540538082014c4158b3a81ef285c0868b75172e3f941238b3c81db37d462481cb1be1039e682804081cb3f4c7eb81c91fb50236046819881bf1cb4030c4e7000601840d140dd80ba053206dc7cb2419035e001809a81a7586c051c0030072028a060c1c71d1d02ee19e80d3008251fc0608133180a035c05d8af281af04040988da281a70104072818a8197000c2d680e70f020cea061c5bf03e902e60f68a168163032c10940a3807e055a04ad5692545024e2c490310392414a041c07f1d2a3a8c14e8e9880d73ecc7db81c91f61016e860824f2175015600180ae805f4f7463e40238682008c017882b298900d601a849d010d00d611a80350dae072c74c4035a1361c94855402998fe0942013c041008e009c01490fd0d4e1a24105805b006a24c4a3d84a701ba328c1338445010653ac65780b100aa07c4110806b02ce15a42ad8c8f0c4a17448e0963280d701ac9a28067046101ae035823080ab009c87e8029010632bc05d8689006a129c498947b01ba273c1ad8ca3088a099c02d86a7041646442d4866f00aa4d14a9592df23de1b743708e2710121d440618b3c80ab009c34490fd0052016c01a893128f603742538ca3010653ac05d89cf06b611141c6806500a9020e0138689006a00a4253893128f603741369345022618c42744035804e00a4353843b0482508401a95b301d900d6353843b047e009c9a3815d006a00440494035804e00a421d82410d4e50840894029800616b40738b63010609c43e1815708761e0401a8ca2804f011c020802908e61a9c03c817d031a009c00382c9296e0ad40949421030201a42228095167a028c1c98d0a814708a475e40958052009c03c818d02fa0ad400182c9025206043538007284211140348473296e0eac02acb3d01a608a475d4027805201e40be83ab08e651ec53780bb00b6037c06b805509aa036c051934501fe53dc04a90091d32077c0134095825a025474d8ffb051e276a051c0bb18ea01a4051812d012a3d0c1938ffa812b57d404a40a380b63a6407280a280ab037c0148079031a0eac239947b0d0602ec10589cf00aa03dc6cc8d570172182a06bcd05044100a653780290082035c072c63b00f5037e05d836281af046c02d80bb025a3a6406b83cb06c9) (ReplayFast.packedGroup 6 0x3a4202dc04d01be337c0ee8e93039a3a3a003c133000d013602d804d1f2e075c7ce4007808e001a030c03f0ab6135caa086dd0061001e09b80ed000e042ca07806102120c1c3f9911d02420372031ca6f01722eea030c0f7026e03b4b5b80070216018c9318060823308548c380dc80c3018453740f7826e03b4003810b00c6503c12381f521fa01e41b280f68217503c077839908e6057a030c06107be596402d4109880a0e82080c66f01f74b7c0dd8802809b016c02681871f29009e3de8bb6800f04cc0848101024a1fcc0848101024a03ec0769263026e503c0238db303a2134ca6480270ffe052c00380ef07420234102410981da04dc09084d3008e36ca080c0fb01da04dc0238db3048503ee0768137007e50ec26b86dd23de014c09981010ad2055c07d4101841a03ee02381d080c703b49318137043600fc26b86dd23de50ec07d800302aa014c03195410ad205ac946801a81f7184cb1c86d9014903b6b5b823280df01bc13a40a984f202a40f781871fa503060608e8c81d7067c0c3810a81d3075c0ec8fda81bf3b6476b81cd1db5037660b80d582ae046a04ec09d0491034600280030107020c0de40cb8322071c0f28e9e813b02740e38097217d02f680d81c7203902ce1cf83a108e2322a052c0050146135a04ed0b7039a42ca04dc1590127048408d40838106071c0f28ecc81073b2c0eb90a080fb0004089816727fe010c2f685630aaa047c14786dd00fa058405985d080ff044c0b384d309a2004436e86db1a8214fc147407d808605844c1940080ef139427186d9013901ce2918ca880df01bc0e680971f1901be7cb81c71f21018603f802b00b705147424059800649d2028c1f9040207940eb90d6806b00d400280030266026c09b825b046620040288101000a000c815900f203e12740654051800a000c099809b006a08cc3f5800b1002096c092812104ce01cc25f823500a24124807901f102a274201ac005026e000c01a825280a32f7400280030266026c0f48bf500a200d412d823310021b5a01ac005024208d40018133013604dc051821509ae00d40874051800a000c25b81c704b608cc3928801203900ee89e86d92586001409b80030076094c00180af10020014119403b800602bc0fe8a6f2586001409b81250426233412b8153031e04740cb802b01d500d600d8033027200d40028125000600ec090826701d209443878747050e30145ba82f3045500ee002801b006604e401a8137287608ca01ad13d0006011c01a8d6c8037001409b8125000600ec38088010162099c0d18bf517fe006c5ee403b800a04dc028803a809b07640e68e8480770014097803b04a201340b78c04809b0014026903680a3503c381812e809b00140978003026e50ec0748b75009a061c87890a905e641ea026cecd1dda0bcc75a404b80be36d201dc15d024250ea01ac05f26a500668f7828e801b03447b9400584760294002800d1c8601da002c06100b2003411d8bf5000a0294001826300a200d400c872300fa0c740264019801a018400180a5000a08ec5fa805904c6014401a801900b600ec02580ed0279016e0068003014a001411d8bf500b201841318051006a00640a0804b027a07248058f45064e47b47fe4035806a20040714035806a016c20086d70a9a085a030c23b001a17948f04051800a029406f400d82660294006823b000a000c09b805080371b1436b400d8006029400d80bd00c2038c0a08005001a0374037400d8006029400d800d017a018402c80e30282059c4158d6d00be47a414082bb104e1b5c04180d50c56024c81e40d5814a006c05e80610006003402c80e3028235b48f482bb0dae0424041cf4703923d2a02cc19d17b9003607d812b000a000c02c80110072053408c800501f6016402181990006029400d80bd01aa29bc11d917f0072020c095819d17ea2f740948a8308fa336c2e48b01001a2e5a094c15705b20b7c4e0828080df01bc6b640598476029402c80fa81bb003c00b800302520ad406e412b814a08ec007805881ab001411d80a500060354059805189a2134c36e86db0026174402840fb817a006c052806104c604aa030c005014a018205ec0a5047602f42f2801b17ea03ec00280a5000604cc0df40fb800a012c05280e3045a050407d813d9e26153481440fb8392024c7a240d19ede07247b6403b8096410c0e49034803700ec3948003003605046b6401b80761ca4393819d0476029400180bd0e9604dc400801b1636032c25e405182ce044c008800f0a7e014414740bd8db201de09b84d08077029401d8751000600140d78703014a08ecad880050006013667c8b748077000c01d8141057e35b201dc19d00762f7201ec13302e900ee0028003029a4f9411d80a50037098c09b8801022e00d402d901d0dae072c10c400582ce044c052801b01a21b7c002813309c5001600d823b2852000c0a380bd051a04f405280e3026620046b68c0500ee05bc002401b826603ec00d813d0006098c01d803d026e1fac8f786e10dc61e8407087891ada01a40378047009901be91281b88077011c052814701f6593c00d86690cce04f4537813710021fd4067808f007605840ca808b043a1e84610839d00ee01ba07dc01b0cd2199c1468147014a038ca0380fa807b19a4333803c81f7138c27286e1002e)))) (q (q (ReplayFast.packedGroup 6 0x11c09b801d0082586a00ec047035a001c00281670052007c03e813700da06640b6801d281e00440998023005e54c4003811304c606b40998047026e135c88e84d3100615541178b7d24e20284a60402fa22206d40c68445031236ccaa489cf06b60234132402980721472011c00704c606b409b940f0266011c16d8023036a36cc96c80f68047098c00281ad026e2e2440195312239001e02381330052008c0ab8007005e01066d99531047900be09b8047026606b400f80290082008c0ab802f000e014c00e940f0022135c88e94c909a61b641d08043009a50840c48361142e3b0411b404d814e037c046828105b5010e36e81570ad247bc2e895b3047901060ab8053281e010c9a1883f09ae532436e8041283215a2020c12125ea088421d963303aa065a011c029000e06b409b8022805f06b409b87fb0126045a011c023092a54c40dc4023a992134c0bb80b7013d001e01481570146001c24a81c3047d001e0148003035a04dc129940f014653240e080d302ae07fc09880a516ea00445ee86d9223a3b04003827b047a2a9c07f8023167d00a60d68047026e00a41238041026e06b4014804f09ae1b74b0d810d048e014c00f801d0266011c602804d0fce05ac02f8017014e016c4c2802e80b700740d68137009e586c88e80470266007c029824709ae1b7402f87db002e04342ad80610116016c537405f809e04344c185d10ad1013609b81ad0052013cb0d801d0266011c026805f1809013e01f8043033101360998047182e013a014c047002200a40998c05035a014c00f801d026e503c03487fb0fce05ac3f9802f01de305c0e88007254a01341d084d709a60b6c0a782ff0dba0d8419283d323de0c0c13680651e0100be005802f0bfe09bc81b4069805201a401f80391f163c0450b4069808e00a40998c05003a06b409b961b009e017e0178055825229ba027c1ad026e586ca078133008e001c08492a505b500be7d98fb7039a3ed2014c011035a00d400181ad026e094c05194c9223a503c0e08053003e0044023816b14de2dd467c856928020e845cb802b2b7e2f7200fc01f008e38040d68137281e04cc10681d10882113c1cd8d1719d235245128d58803f083c10681ad026e503c0998047003e305c0db81cf2c362c2403482db1679007e0238e010892113c0d681372cea0f6c3f5801f13c2031c537401fa81e017c1398b09167900760998137027d00460d68133026e00bc03b804f0296015400e801f002206b401480a8809f00bc09981ad2c9d00a600f81ed008e04cc5378c05019206b4099802f029604dc0148056805f052c02a801d003e07b40088047026629bc0d68137009e04bc3f58051180a00bc05780c90206192a057c0af1fa6041474840af8182075c0f28fd0805f009466f802f015e0784060402f83be00ba027c14b00aa007400f81ed0022011c0998a6f035a04dca07804f0fd649e409d81f519be301401580af0192123c31140af9ec6075c73e404f835a04dca07814b00aa007400f8011008e04cc537805b00864d0c26b8803009e040c120822e809f065c8fb846b0ee100be2ff81dd1d0500b6017804f1fba3d947e98fed1fbe1e4c2ec802c809f00ac0e38f60805f00ac7b1401d8346013c0d68047015a00440998a6f026e0b4400e802f02720244057402f821a00ba00ec0bb026606b402380ad05a204dc04a8091003e00440238a6f035a04dc3d991d500de02740ee801d01ca025e04b81c71fb1013e023814b003e06b402780ac815f065c015806e809f02bc15b811e803f00440a58047026606b409b801f009e055c24880af023612bc0018121087a02b40408ca929ea0b44119404f982e07440c1861b2549007e02381a10022052c0d68133026e0494057804f0006065c03181210236055c0e8858b08da03cc06c81190ae500460a58005015e007c236801106bd007e00f814b0266011c257858b09220742008c047003e04dc09981ad02960044b5b80af000a03e496c82b910060474084911d2a6207aa08ec1ad01c503e60a58047003e068409b804f032e04cc0d680110002044c0b3800514de039c07c81d104e21fac16d96b9023903e610681eb0922394cad98d9d0cde53b413840e7800a039a027c14b0266011c07c827f03a100460028010803f00140d685b50226011c53781370282013c12083a702fa1f349ea819723c2390cadc846d019e475400f8574809f05043f28133035a153c3f581ed029602bc0898005008e29bc09b804f015a0b0c15b965b023e04e409e812b005f07d423784e9005d05060f6814b015e0014023813314de06b4113804f015a0adc08f8140809f1e34027817f0406285a0a0c227000a06b42da81ed029602bc000811302ce011c0998a6f015a0b4415b8091100604e409e812b041607d40e98557238206aa095c005035a011c09b8095025504f63c68115049607747d582551e5904ae0998c05008e07b40958a6e8273052c099813723aa496436e86d91c86200c0be87e082573d7c094c1a715e5047e2ac95c08023059c95280810022305c2478dd4823b033cb5b80e2822309f4072401d80de00740ee8284821705bc03d8e9e80cb0194088405b80b60132084cc1703a20f5407bd11d1005037e06f80f7217a061c85f40f783b2075c861405b80b6337c0ed81e103ae3f3206ece93039a) (q (ReplayFast.packedGroup 6 0x26001801d002a082c00493470022155c0184009802a0074131820b0006001400381ad0266011c09b80090aae0754239805700be038a008c01d04c6000c00381ad0266011c09b807900ae0036125800d006e29ba004c01d02ce0054090828f000600041318133026e013a001c01d000604cc0d6964f000a3014023802114dd000e001801d000a06b4023815b036a000c00a801d000a06b40998047015a056c012818080071fac09981ad003a593c0028c0504c6001c023800b0006021c10480408007011c537801d0fd6011c00b8123001604cc0d6964f000a3014004802b00060082004c0470022005400e80170266001460281ad026e07143b090fd142e2bcc02a807b025a12243a6874b183a1b9444d8009110e079c01781e2805704547a08207202900860858a16802f1e340d68015003a4dec39187eb02ce098c09080070266011c09b822901c229bc3c584490a7654bc2ba808f0ba2005c622401d808e29bc00e87fb00a20054090801d0ff604cc0158047004203540e840258e961d345bf8157041a04840b281632b5e4c92010c1ad000e04cc00e964f0ff600ac01680b1004a0054008825f007a013415c80cd010612740228a1703360082026c01d007a1ca40d680070ff6005499a809a807b06b4099801d2c9e00ac01e81ad000e00b400881b3142e2cf41a38082807b097c0038133003a1fec01587eb0fea005409080470e9a1d2c14880cd007a101c02683750cba046a026c02d002a00443728761142e0d84093403d96fe0054090813702ae125406d91ef2b5e1b92016c01d002a001c0d68133008e01749528081015a4f7460b8495057e1d343a5826b01b60932015c133035a0074b2787eb000e3014015803d017a10ba015c007003a00ac0d6804700a602b43f5813700b6017c165828302663014b2787f5009a00b40ee826f1f2a17fc7d1404d800e007401581ad008e014c00a87fb026e016c02f80030266593c00881f10fba013202fc4e92545016e00e87eb005606b40238053015a1d2c3a682cb000604ccb2787fb0fea00540038011026e096409d8e3d2c6659bc04a8229036a082c23980cd1bba1b943b0804d838a01540264053803a1fec028c1ad002200d2015c1ad000e04cc00e964f004a02bc0ef87eb00a203f4602401d835a001c00e804701da29bc02980a8803b001c0d68133012208ca00ac007035a04cc0238a6f003a017c01580150226016c04880538286077c0a48ea0802b00740d681330a9e014c02f802b035a04cc00e8c7f008e29bc09b8061041a055c00a406187ba03245dc81a515e1015602a8c0480a706b4000805280bf06b4b5b801c80b706b4099801d23e620e40238137021a044cab4819300c500ae099802b035a593c00e402b803a001c0d68133026e00ac05481670226000468b8014809f06ac0b094ed048900ae00e8133012100760d680e70056001c00e82888007000c16880ac809b3f247e381c71f8900f67e78fcd038e3f2a00ec04714de04cc01e804f00be00746028137034e2bb40618a7a803b017c027804d0fd600ac0238a6f000e04dc0a8805b003a35ac0cb405f826630140238a6f035a04dc0d381a900be00741458aec803b01340d68007008e29bc07387eb0ff600f400e8025016201440ef849d0bfe034405c8ee8803b0134023804f0ff61fac3fa80e7005600440d6813700ca0b2c0308035087a025405c80b31fda00745cb40658156093ca5c800b088a17fc059808d2039018602687fb002206b401a804d05961d34168804f01ce06b402380f50172172c13b808916e9017e0238a6f034e00ac02f815715a5017e0d6813700be2bb2027c04d0ff6039c0238a6f035a04cc09b81f1180a069c576804f00bf1b14575404f809a1fec07381f1008e29bc0998c05034e2bac00387eb0266301402d81690ff607c409b81a715da16fc39c81ad0cf2176c492890d009e01c40f481f280b7016c2ff90b303ba3e3202dd0b903ba3e4a027c02500a2077c2ff81f6807b039c0038011035a04cc09b803d17922f3436281e9205500f6023802b007a004453781a902ae2b4c5d2403d808e29bc008803c809b039c0038049835a08ca021c0e5012e04447e8403783ba01aa015c0e7005500c6000811302ce098c099813701f60a3a015c04714de001c0d681330086017402492a5015a020461f93dd006e305c24a8199009a08cc3fa87eb05a200c415f80b907b23fb40158075044a0314783402b808e29bc09b802a809b06b402380ad000e04dc04e804d006200aa026cf891f0a071c7c34049800e00440d682330ff606b401a4043808e29bc00381ad0086000c10d815518ea032c5dd4043808e29bc0d680b90446285a018c7eb0fea04ec04c82b304b900be24e804880470374747401f81d23f640c38fd6803b08948624007803e06b40998047026e001c03e801d004600c401780b5005101060c28fbe806329bc65480ce805f001c000811302ce098c00f8133026e1554337802f00261744a768799100500be0038001003e059c08985550cde04dc0238133035a0074011807d000a135c36e85d1002e029c014c0cf14dd008e000811302ce305c26b84d30dba1554018401d800e0004089816704c6007c0d68133026e007424a823f0372008c03f85550201008e00281ad026e54c4b0d401d800e059c00281ad0266) (ReplayFast.packedGroup 4 0x1e24009801502e6009c60040159f4e3e6c2bd8fa080270e1c05f85ff1f023e641948f82802307ec1c3806e801f32a41194009800200140018801025e06b409b80092876086c05c903704724112004c00100061ffc09281ad000a2004097818b026604dc0908573007e135c00d80211809001600080030ffe20040d68133026e024403b8125033e099c06b80b8800306b40018801008e0024b5b813702660244272800f09c61b6426b801102260004002806700a900467db8fb103de3a22004c005000620040d68047001200340718e0100f9003600181ad008e04dc056841b00bd002600187ef001600143fc81ad0266011c004800d015a106c1638c05002217fc7b7903f026a3faa008cf5f1f7604d47d4400d8012000c3f7800b100206b40998047180a041c537808503b205e2004c005000620040d68133008e04dc00380e30012044c0b38db303a2135c269820d0dba155400c4009800a04cc6028137035a000c400800701c601b40cc940f008e101420783c91a0205bc2068f6e800f000c0d68133008e02b42078080800706b40998047000e007400280030022038c00492a50026056c0c04009826e011c0d68009003a001400180070022038c04a800c802304cc0d68009008e04dc04896b709ca55a4014400d8006001c0d680470019))) (q (ReplayFast.packedGroup 3 0xc4008133008e305c02a801f0045001e0028001000620040d6813702e208ca002c18b0002000c3ff81ad026e0014004800f000e002c006810f00e500360018801000a0004024400b800620040028009000206b401c8232800f000c0d68001100204cc0238137180a02b4003800d0836103c0058039008601bc5cb81a901e1002e099800a801f00240c58003100206b40028001026604dc019800f02420044005c00b1809004600080030ffe20040d68137046608d4052803b0069002e00181ad008e012c02c87ef1002002c00087ff0ff204cc09b80ad000e0034b37841b081e0b1c5cb87470022475436c86db0362) (q (ReplayFast.packedGroup 1 0x20040d68133026e00140038009299202440cf80eb029100260d681331b79001e002800100061ffc40081ad026e001c09794c9230e046c0ab8001035a) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40066 : (runProg 6 (evenMask 217) (s40066,get4 s40066 0) p40066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h80 h87 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u23 := (R (R (R (R (R Z5582 u56 56) u62 62) u87 87) u120 120) u126 126)
  have good : Claims4 f s40066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3098 108) 124),(R (R Z7415 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z618,(R (R Z4855 u56 56) u120 120),Z618,Z618⟩,⟨Z1441,(R (R Z5849 u56 56) u120 120),Z1441,Z1441⟩,⟨(R Z2210 u44 44),Z6518,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z162,Z3427,Z7567,Z162⟩,⟨(R (R Z988 u81 81) u87 87),Z5081,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z6754,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3639,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1122,(R (R Z5323 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1321,Z5601,Z1321,Z1321⟩,⟨(R u39 Z1989 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7218,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3258,(R (R Z7438 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R (R Z4917 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1457 124),Z5942,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6562,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z185,Z3467,Z7643,Z185⟩,⟨Z1004,Z5142,Z1004,Z1004⟩,⟨Z1628,Z6090,Z1628,Z1628⟩,⟨(R u45 Z2398 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z357,Z3708,Z357,Z357⟩,⟨Z1146,Z5375,Z1146,Z1146⟩,⟨(R u108 Z1858 108),Z6246,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2591 49),Z6974,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z513,Z4740,Z513,Z513⟩,⟨Z1357,Z5657,Z1357,Z1357⟩,⟨Z2043,Z6392,Z2043,Z2043⟩,⟨(R u113 Z2939 113),Z7269,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R (R Z7459 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4957,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5980,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6612,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z247,Z3538,Z7704,Z247⟩,⟨Z1026,Z5198,Z1026,Z1026⟩,⟨(R Z1735 u33 33),Z6124,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u108 Z2472 108),Z6809,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z386,Z3760,Z386,Z386⟩,⟨(R u23 Z1203 23),(R (R Z5417 u62 62) u126 126),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R Z2651 u56 56),(R (R Z7070 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z546,Z4769,Z546,Z546⟩,⟨Z1386,(R (R Z5707 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u45 Z2089 45),Z6436,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3022 u60 60),Z7323,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3366,(R (R Z7485 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z927,(R (R Z5008 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1503 29),Z6018,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3591,Z7746,Z285⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5268,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1811,Z6162,Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6840,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5471 u62 62) u126 126),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2731,Z7178,Z2731,Z2731⟩⟩,⟨⟨Z579,Z4803,Z579,Z579⟩,⟨Z1412,(R (R Z5752 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u108 Z2165 108),Z6476,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3051,Z7391,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7423 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4864 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1445,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z1445,Z1445⟩,⟨(R u108 Z2218 108),Z6532,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z166,Z3437,Z7578,Z166⟩,⟨Z992,Z5093,Z992,Z992⟩,⟨(R u29 (R u23 Z1567 23) 29),Z6060,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,⟨(R u109 Z2364 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z3649,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨Z1132,Z5343,Z1132,Z1132⟩,⟨(R u108 Z1846 108),Z6212,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2555 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨Z1328,Z5608,Z1328,Z1328⟩,⟨(R u39 Z1996 39),Z6354,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7240,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,(R (R Z7444 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z722,(R (R Z4935 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1468 29),Z5956,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2275 108),Z6572,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z190,Z3493,Z7654,Z190⟩,⟨Z1008,Z5150,Z1008,Z1008⟩,⟨(R Z1632 u16 16),Z6100,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2420 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z365,Z3719,Z365,Z365⟩,⟨(R u23 Z1155 23),Z5381,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u108 Z1862 108),Z6254,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2605 113),Z7037,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z522,Z4750,Z522,Z522⟩,⟨Z1362,Z5663,Z1362,Z1362⟩,⟨Z2067,Z6406,Z2067,Z2067⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7293 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,(R (R Z7464 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z904 u17 17),Z4965,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1491 93),Z5988,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6620,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z263,Z3547,Z7711,Z263⟩,⟨Z1030,(R (R Z5218 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6818,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z395,Z3764,Z395,Z395⟩,⟨(R u23 Z1209 23),(R (R Z5441 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1937,(R (R Z6294 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u124 Z2662 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z556,Z4774,Z556,Z556⟩,⟨Z1394,Z5719,Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),Z7335,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,Z7489,(R u65 Z128 65)⟩,⟨(R Z933 u81 81),(R (R Z5025 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1526 u62 62),Z6028,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3602,Z7772,Z289⟩,⟨Z1095,(R (R Z5281 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1815 u97 97),(R (R Z6174 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2523 49),Z6848,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,⟨(R u29 Z1261 29),Z5488,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R (R Z6320 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7189 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4812,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1416,(R (R Z5785 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u108 Z2175 108),Z6486,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3085 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7428 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4885 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1449 124),Z5883,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2223 108),Z6540,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z174,Z3455,Z7587,Z174⟩,⟨Z996,Z5117,Z996,Z996⟩,⟨(R u93 Z1582 93),Z6068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6771,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3672,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1136,Z5357,Z1136,Z1136⟩,⟨Z1850,Z6224,Z1850,Z1850⟩,⟨Z2575,(R (R Z6936 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z504,Z3884,Z504,Z504⟩,⟨Z1345,(R (R Z5621 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R (R Z2839 u87 87) u103 103),Z7251,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3297 124),(R (R Z7449 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4941,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1473 29),Z5964,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6586,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z194,Z3500,Z7665,Z194⟩,⟨Z1018,(R (R Z5174 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1656 u80 80),Z6107,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2456 u44 44),Z6794,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z374 u16 16),Z3735,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1167 23),(R (R Z5388 u62 62) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z7055,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z535,Z4755,Z535,Z535⟩,⟨Z1370,(R (R Z5678 u62 62) u126 126),Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z6414,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,(R (R Z7474 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z908 u17 17),Z4985,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1495 93),Z5996,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z270,Z3574,Z7733,Z270⟩,⟨Z1034,(R (R Z5245 u62 62) u126 126),Z1034,Z1034⟩,⟨(R Z1759 u97 97),Z6140,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2495 49),Z6823,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z402,Z3794,Z402,Z402⟩,⟨(R Z1227 u56 56),(R (R Z5450 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1946,(R (R Z6301 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2677 u120 120),Z7084,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z561,Z4787,Z561,Z561⟩,⟨Z1402,(R (R Z5736 u62 62) u126 126),Z1402,Z1402⟩,⟨(R Z2133 u97 97),Z6454,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z3032 124),Z7353,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z141,Z3399,Z7500,Z141⟩,⟨(R Z960 u17 17),(R (R Z5053 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1531 93),Z6036,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6708,Z2329,Z2329⟩⟩,⟨⟨Z293,Z3616,Z7782,Z293⟩,⟨Z1107,(R (R Z5299 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1821,Z6182,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6855,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z472,Z3848,Z472,Z472⟩,⟨(R u93 Z1287 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R (R Z6332 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7194 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z599,(R (R Z4834 u56 56) u120 120),Z599,Z599⟩,⟨Z1424,(R (R Z5803 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2180,Z6496,Z2180,Z2180⟩,⟨(R u124 Z3089 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3234,(R (R Z7433 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),(R (R Z4900 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1453,Z5907,Z1453,Z1453⟩,⟨Z2235,Z6554,Z2235,Z2235⟩⟩,⟨⟨Z180,Z3462,Z7633,Z180⟩,⟨Z1000,Z5132,Z1000,Z1000⟩,⟨(R u93 Z1595 93),Z6080,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3682,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1142,Z5367,Z1142,Z1142⟩,⟨Z1854,(R (R Z6236 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z4734,Z509,Z509⟩,⟨Z1353,(R (R Z5649 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z6384,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),Z7261,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R (R Z7455 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z768,(R (R Z4950 u62 62) u126 126),Z768,Z768⟩,⟨(R u29 Z1483 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6594,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,Z7695,(R u65 Z227 65)⟩,⟨Z1022,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z1022,Z1022⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R (R Z2460 u16 16) u44 44),Z6805,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z380,Z3741,Z380,Z380⟩,⟨(R u23 Z1172 23),(R (R Z5408 u56 56) u120 120),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6276,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2628,Z7064,Z2628,Z2628⟩⟩,⟨⟨Z542,Z4761,Z542,Z542⟩,⟨Z1381,(R (R Z5694 u56 56) u120 120),Z1381,Z1381⟩,⟨(R (R Z2081 u103 103) u120 120),Z6426,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2999,(R (R Z7303 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,(R (R Z7479 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z923,(R (R Z4998 u56 56) u120 120),Z923,Z923⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6664,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z277,Z3581,Z7740,Z277⟩,⟨Z1038,(R (R Z5256 u62 62) u126 126),Z1038,Z1038⟩,⟨(R Z1763 u97 97),Z6154,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2506 113),Z6831,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1244,(R (R Z5460 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1956,(R (R Z6306 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7114,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z4793,Z565,Z565⟩,⟨Z1408,Z5742,Z1408,Z1408⟩,⟨Z2156,Z6462,Z2156,Z2156⟩,⟨Z3038,Z7364,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z158,Z3413,Z7521,Z158⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5069 u56 56) u120 120),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1553,(R (R Z6044 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z297,Z3632,Z297,Z297⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨Z1828,Z6192,Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6860,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨(R Z1304 u81 81),(R (R Z5508 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1978 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4847 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1437 u60 60),(R (R Z5816 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2204,Z6504,Z2204,Z2204⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7411 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3100 124),(R (R Z7417 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4857 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,(R (R Z5852 u62 62) u126 126),Z1442,Z1442⟩,⟨(R Z2211 u44 44),Z6520,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z163,Z3430,Z7568,Z163⟩,⟨Z989,(R (R Z5084 u56 56) u120 120),Z989,Z989⟩,⟨(R u29 (R u23 Z1564 23) 29),Z6054,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨(R u109 Z2359 109),Z6755,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3641,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1124,Z5340,Z1124,Z1124⟩,⟨(R Z1842 u44 44),Z6202,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2552 113),Z6897,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨Z1322,Z5602,Z1322,Z1322⟩,⟨(R u39 Z1990 39),(R (R Z6348 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2787,Z7229,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3259,(R (R Z7439 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R (R Z4919 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1458 124),Z5946,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2272 108),Z6564,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z187,Z3488,Z7644,Z187⟩,⟨Z1005,(R (R Z5144 u56 56) u120 120),Z1005,Z1005⟩,⟨(R Z1629 u16 16),Z6092,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z359,Z3710,Z359,Z359⟩,⟨Z1147,Z5376,Z1147,Z1147⟩,⟨(R u108 Z1859 108),Z6248,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2602 113),Z6983,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z515,Z4744,Z515,Z515⟩,⟨Z1358,(R (R Z5659 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2045,Z6394,Z2045,Z2045⟩,⟨Z2942,Z7270,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R (R Z7460 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z776,Z4959,Z776,Z776⟩,⟨(R u93 Z1488 93),Z5982,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2290 108),Z6614,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z255,Z3540,Z7706,Z255⟩,⟨Z1027,(R (R Z5204 u56 56) u120 120),Z1027,Z1027⟩,⟨(R Z1736 u33 33),Z6126,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u108 Z2473 108),Z6810,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z389,Z3761,Z389,Z389⟩,⟨(R u23 Z1204 23),Z5432,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1931,Z6286,Z1931,Z1931⟩,⟨(R Z2652 u60 60),(R (R Z7071 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z550,Z4771,Z550,Z550⟩,⟨Z1388,Z5710,Z1388,Z1388⟩,⟨(R u45 Z2095 45),Z6438,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3023 u60 60),Z7331,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3368,(R (R Z7486 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z930 u81 81),Z5014,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1505 29),Z6020,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3594,Z7747,Z286⟩,⟨(R u93 Z1076 93),Z5271,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6164,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5474,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1963,(R (R Z6315 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2734,Z7179,Z2734,Z2734⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4804,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1413,(R (R Z5757 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u108 Z2166 108),Z6478,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3079 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3125 29) 45),(R (R Z7424 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4866 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1446 124),(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2219 108),Z6534,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z167,Z3451,Z7580,Z167⟩,⟨Z993,(R (R Z5098 u56 56) u120 120),Z993,Z993⟩,⟨(R u29 (R u23 Z1568 23) 29),Z6062,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨(R Z2381 u126 126),Z6766,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z328,Z3651,Z328,Z328⟩,⟨Z1133,Z5345,Z1133,Z1133⟩,⟨Z1847,Z6216,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨Z1335,Z5610,Z1335,Z1335⟩,⟨(R u39 Z1999 39),Z6356,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7242,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3264,(R (R Z7445 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z724,Z4937,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5958,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6578,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z191,Z3495,Z7659,Z191⟩,⟨Z1009,(R (R Z5153 u56 56) u120 120),Z1009,Z1009⟩,⟨(R Z1653 u80 80),Z6102,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2421 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z366,Z3722,Z366,Z366⟩,⟨(R u23 Z1158 23),Z5383,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1863,Z6256,Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z528,Z4751,Z528,Z528⟩,⟨Z1365,Z5666,Z1365,Z1365⟩,⟨Z2069,Z6408,Z2069,Z2069⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7294 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,(R (R Z7465 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z905 u17 17),Z4979,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1492 93),Z5990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6622,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z267,Z3563,Z7720,Z267⟩,⟨Z1031,(R (R Z5220 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1751,Z6134,Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6819,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z398,Z3765,Z398,Z398⟩,⟨Z1213,Z5442,Z1213,Z1213⟩,⟨Z1940,(R (R Z6296 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 Z2663 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z557,(R (R Z4782 u62 62) u126 126),Z557,Z557⟩,⟨Z1395,(R (R Z5721 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6448,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),Z7343,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,Z7490,(R u65 Z129 65)⟩,⟨(R Z934 u81 81),(R (R Z5027 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1527 93),Z6030,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6694,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3613,Z7773,Z290⟩,⟨Z1096,(R (R Z5283 u62 62) u126 126),Z1096,Z1096⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6176 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z460,Z3842,Z460,Z460⟩,⟨(R u29 Z1267 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,(R (R Z6326 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7191 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨Z1418,(R (R Z5788 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u108 Z2176 108),Z6488,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7402 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R (R Z7429 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4887 u62 62) u126 126),Z671,Z671⟩,⟨Z1450,Z5886,Z1450,Z1450⟩,⟨(R u108 Z2224 108),Z6546,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z177,Z3456,Z7589,Z177⟩,⟨Z997,Z5118,Z997,Z997⟩,⟨(R u93 Z1583 93),Z6070,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6773,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3675,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1137,(R (R Z5359 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1851,Z6228,Z1851,Z1851⟩,⟨(R u49 Z2576 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,⟨Z1347,(R (R Z5623 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u39 Z2031 39),Z6366,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),Z7255,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R (R Z7451 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1474 29),Z5966,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2281 108),Z6588,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,Z7688,(R u1 Z195 1)⟩,⟨Z1019,(R (R Z5176 u62 62) u126 126),Z1019,Z1019⟩,⟨(R Z1657 u80 80),Z6108,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6795,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z377 u16 16),Z3737,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1169 23),Z5389,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6264,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),Z7056,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z536,Z4756,Z536,Z536⟩,⟨Z1374,Z5687,Z1374,Z1374⟩,⟨(R Z2078 u103 103),Z6416,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z2987 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R (R Z7475 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z920,(R (R Z4989 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1496 93),Z5998,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z273,Z3575,Z7735,Z273⟩,⟨Z1035,Z5248,Z1035,Z1035⟩,⟨(R Z1760 u97 97),Z6146,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2496 49),Z6828,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3795,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1238,(R (R Z5452 u62 62) u126 126),Z1238,Z1238⟩,⟨Z1948,(R (R Z6302 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2681,Z7091,Z2681,Z2681⟩⟩,⟨⟨Z562,Z4788,Z562,Z562⟩,⟨Z1403,Z5737,Z1403,Z1403⟩,⟨Z2136,Z6456,Z2136,Z2136⟩,⟨(R u124 Z3034 124),Z7354,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z146,Z3401,Z7501,Z146⟩,⟨Z970,(R (R Z5056 u62 62) u126 126),Z970,Z970⟩,⟨(R u93 Z1532 93),Z6038,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6714,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z294,Z3618,Z7784,Z294⟩,⟨Z1108,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z1108,Z1108⟩,⟨Z1822,Z6184,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6857,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z475,Z3849,Z475,Z475⟩,⟨(R u93 Z1292 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z6334 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2770,(R (R Z7196 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4836 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1425,(R (R Z5807 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2182,Z6498,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7407 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3235,(R (R Z7434 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z696,(R (R Z4903 u62 62) u126 126),Z696,Z696⟩,⟨(R u124 Z1454 124),Z5910,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2241,Z6556,Z2241,Z2241⟩⟩,⟨⟨Z181,Z3463,Z7634,Z181⟩,⟨Z1001,(R (R Z5136 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1606,Z6084,Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z353,Z3684,Z353,Z353⟩,⟨Z1143,(R (R Z5369 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u108 Z1855 108),Z6238,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2588 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z4735,Z510,Z510⟩,⟨Z1354,(R (R Z5652 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u39 Z2037 39),Z6386,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),Z7262,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R (R Z7456 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z4951,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6596,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,Z7696,(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5189 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R (R Z2461 u16 16) u44 44),Z6806,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z382,Z3756,Z382,Z382⟩,⟨(R u23 Z1173 23),(R (R Z5410 u62 62) u126 126),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 Z1905 109),Z6278,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2644,Z7066,Z2644,Z2644⟩⟩,⟨⟨Z543,(R (R Z4764 u56 56) u120 120),Z543,Z543⟩,⟨Z1383,(R (R Z5696 u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2082 u120 120),Z6428,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3011,(R (R Z7304 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R (R Z7481 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z924,(R (R Z5000 u62 62) u126 126),Z924,Z924⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6666,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3582,Z7742,Z281⟩,⟨Z1039,Z5262,Z1039,Z1039⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z429,Z3811,Z429,Z429⟩,⟨(R Z1248 u87 87),(R (R Z5462 u62 62) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1957,(R (R Z6308 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z7126,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,(R (R Z4795 u56 56) u120 120),Z567,Z567⟩,⟨Z1409,(R (R Z5743 u56 56) u120 120),Z1409,Z1409⟩,⟨(R Z2158 u44 44),Z6464,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3042,Z7371,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z159,Z3415,Z7533,Z159⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5071 u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6737,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z298,Z3633,Z298,Z298⟩,⟨Z1116,Z5318,Z1116,Z1116⟩,⟨Z1830,Z6194,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6861,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3855,Z488,Z488⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R u39 Z1983 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),(R (R Z7201 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4849,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1438 u60 60),(R (R Z5839 u56 56) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2205,Z6510,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,(R (R Z7419 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4858,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1443 124),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2212 u44 44),Z6524,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z164,Z3432,Z7570,Z164⟩,⟨Z990,(R (R Z5086 u62 62) u126 126),Z990,Z990⟩,⟨(R u29 Z1565 29),Z6056,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z6756,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z3642,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z1125,Z5341,Z1125,Z1125⟩,⟨(R Z1844 u44 44),Z6204,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2553 113),Z6901,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨Z1323,(R (R Z5604 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z1994 39),Z6350,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 (R u23 Z2803 23) 39),Z7238,(R u39 (R u23 Z2803 23) 39),(R u39 (R u23 Z2803 23) 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3260,(R (R Z7440 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),Z4924,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1459 124),Z5947,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2273 108),Z6568,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z188,Z3489,Z7651,Z188⟩,⟨Z1006,(R (R Z5146 u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1630 u16 16),Z6094,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2411 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z360,Z3712,Z360,Z360⟩,⟨(R u23 Z1149 23),(R (R Z5378 u56 56) u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1860,Z6250,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z7011,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z518,(R (R Z4747 u56 56) u120 120),Z518,Z518⟩,⟨Z1359,(R (R Z5661 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2048,Z6402,Z2048,Z2048⟩,⟨Z2946,Z7286,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R (R Z7462 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4962 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1489 93),Z5984,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6616,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3542,Z7709,Z261⟩,⟨Z1028,(R (R Z5206 u62 62) u126 126),Z1028,Z1028⟩,⟨(R Z1737 u33 33),Z6128,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2475,Z6812,Z2475,Z2475⟩⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,⟨(R u23 Z1206 23),Z5434,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1934,Z6288,Z1934,Z1934⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7072 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z551,Z4772,Z551,Z551⟩,⟨Z1389,(R (R Z5713 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u45 Z2096 45),Z6440,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3024 u60 60),Z7333,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R (R Z7487 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z931 u81 81),(R (R Z5017 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1506 29),Z6024,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6688,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z287,Z3595,Z7756,Z287⟩,⟨(R u93 Z1077 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6170,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6846,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1253 u120 120),(R (R Z5477 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1966,(R (R Z6316 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2744,Z7180,Z2744,Z2744⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4809 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1414,(R (R Z5775 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 (R u93 Z3147 93) 109),(R (R Z7425 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4872 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,Z5874,Z1447,Z1447⟩,⟨(R u108 Z2220 108),Z6536,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z172,Z3452,Z7582,Z172⟩,⟨Z994,(R (R Z5100 u62 62) u126 126),Z994,Z994⟩,⟨(R u29 Z1569 29),Z6064,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6769,Z2382,Z2382⟩⟩,⟨⟨Z331,Z3656,Z331,Z331⟩,⟨Z1134,Z5352,Z1134,Z1134⟩,⟨Z1848,Z6218,Z1848,Z1848⟩,⟨(R u113 Z2557 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z502,Z3882,Z502,Z502⟩,⟨Z1341,(R (R Z5615 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z6358,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7248,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,(R (R Z7447 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z4939,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5960,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6580,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z192,Z3496,Z7662,Z192⟩,⟨Z1016,(R (R Z5161 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1654,Z6104,Z1654,Z1654⟩,⟨(R u109 Z2424 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z369,Z3724,Z369,Z369⟩,⟨(R u23 Z1160 23),Z5384,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u108 Z1864 108),Z6258,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2613 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z531,Z4752,Z531,Z531⟩,⟨Z1368,(R (R Z5668 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2071,Z6410,Z2071,Z2071⟩,⟨(R Z2970 u60 60),(R (R Z7295 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R (R Z7466 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z906 u17 17),Z4980,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6624,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z268,Z3566,Z7722,Z268⟩,⟨Z1032,Z5236,Z1032,Z1032⟩,⟨Z1755,Z6136,Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6820,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3767,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1215,Z5447,Z1215,Z1215⟩,⟨Z1943,(R (R Z6298 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u124 Z2669 124),(R (R Z7078 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z559,Z4783,Z559,Z559⟩,⟨Z1396,Z5732,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6450,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),Z7344,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,Z7495,(R u65 Z130 65)⟩,⟨Z936,(R (R Z5040 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1528 93),Z6032,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3614,Z7774,Z291⟩,⟨Z1102,(R (R Z5294 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z466,Z3843,Z466,Z466⟩,⟨(R u93 Z1281 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R Z6328 u16 16) u80 80),Z1971,Z1971⟩,⟨(R Z2757 u56 56),(R (R Z7192 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z594,Z4829,Z594,Z594⟩,⟨Z1419,(R (R Z5798 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u108 Z2177 108),Z6492,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3087 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3216,(R (R Z7430 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z4890 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1451,Z5890,Z1451,Z1451⟩,⟨(R u108 Z2225 108),Z6548,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z178,Z3458,Z7620,Z178⟩,⟨Z998,(R (R Z5123 u56 56) u120 120),Z998,Z998⟩,⟨(R u93 Z1591 93),Z6072,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3679,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1139,(R (R Z5361 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u108 Z1852 108),Z6232,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2577 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,⟨Z1348,(R (R Z5639 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u39 Z2032 39),Z6368,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2916,Z7257,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3309 124),(R (R Z7452 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z750,Z4943,Z750,Z750⟩,⟨(R u29 Z1475 29),Z5968,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6590,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z218,Z3505,Z7689,Z218⟩,⟨Z1020,(R (R Z5179 u56 56) u120 120),Z1020,Z1020⟩,⟨(R Z1658 u80 80),(R (R Z6110 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6797,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R Z378 u16 16),Z3738,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1170 23),(R (R Z5399 u56 56) u120 120),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u45 Z1879 45),Z6270,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),Z7057,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z537,Z4757,Z537,Z537⟩,⟨Z1377,(R (R Z5689 u56 56) u120 120),Z1377,Z1377⟩,⟨(R (R Z2079 u103 103) u120 120),Z6418,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R Z7477 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z921,Z4991,Z921,Z921⟩,⟨(R u93 Z1497 93),Z6000,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z275,Z3578,Z7738,Z275⟩,⟨Z1036,Z5249,Z1036,Z1036⟩,⟨(R Z1761 u97 97),Z6148,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2499 49),Z6829,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3797,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1239,Z5453,Z1239,Z1239⟩,⟨Z1951,(R (R Z6303 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z7096,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,Z4789,Z563,Z563⟩,⟨Z1406,(R (R Z5739 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2144,Z6458,Z2144,Z2144⟩,⟨(R u124 Z3035 124),Z7356,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z147,Z3403,Z7506,Z147⟩,⟨Z971,Z5062,Z971,Z971⟩,⟨(R u93 Z1534 93),Z6040,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z295,Z3619,Z7805,Z295⟩,⟨Z1111,(R (R Z5309 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1824,Z6186,Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z6858,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3850,Z478,Z478⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z6336 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2779,(R (R Z7197 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u108 Z601 108),Z4838,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1427,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z1427,Z1427⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3237,(R (R Z7435 u16 16) u80 80),Z35⟩,⟨Z714,Z4910,Z714,Z714⟩,⟨(R u124 Z1455 124),Z5915,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2269 108),Z6558,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z183,Z3464,Z7635,Z183⟩,⟨Z1002,Z5138,Z1002,Z1002⟩,⟨Z1624,Z6086,Z1624,Z1624⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z354,Z3688,Z354,Z354⟩,⟨Z1144,(R (R Z5371 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1856,Z6242,Z1856,Z1856⟩,⟨(R u49 Z2589 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z511,Z4736,Z511,Z511⟩,⟨Z1355,Z5653,Z1355,Z1355⟩,⟨(R u39 Z2039 39),Z6388,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),Z7266,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R (R Z7457 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),Z4953,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),Z5976,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2286 108),Z6606,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3530,Z7697,(R u65 Z233 65)⟩,⟨Z1024,(R (R Z5192 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1730,Z6120,Z1730,Z1730⟩,⟨(R u108 Z2466 108),Z6807,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z383,Z3758,Z383,Z383⟩,⟨Z1201,(R (R (R (R Z5413 u56 56) u62 62) u120 120) u126 126),Z1201,Z1201⟩,⟨(R u109 Z1906 109),Z6280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7068 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z544,(R (R Z4766 u62 62) u126 126),Z544,Z544⟩,⟨Z1384,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z1384,Z1384⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨Z3018,(R (R Z7305 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R (R Z7483 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z925,Z5002,Z925,Z925⟩,⟨(R u29 Z1501 29),Z6014,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6668,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3585,Z7744,Z282⟩,⟨Z1040,(R (R Z5264 u56 56) u120 120),Z1040,Z1040⟩,⟨(R u39 Z1770 39),Z6158,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2508 113),Z6838,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5464,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1960,(R (R Z6310 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z7163,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨Z1410,(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),Z1410,Z1410⟩,⟨(R Z2159 u44 44),Z6470,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3043,Z7374,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z160,Z3417,Z7554,Z160⟩,⟨(R (R Z985 u81 81) u87 87),Z5075,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u29 (R u23 Z1555 23) 29),Z6048,(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,⟨(R u45 Z2338 45),Z6748,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z299,Z3635,Z299,Z299⟩,⟨Z1117,Z5320,Z1117,Z1117⟩,⟨Z1831,Z6196,Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6862,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3856,Z491,Z491⟩,⟨Z1309,Z5592,Z1309,Z1309⟩,⟨(R u39 Z1984 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7204,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u108 Z611 108),Z4850,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1439 u60 60),Z5842,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2207,Z6512,Z2207,Z2207⟩,⟨(R u124 Z3096 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3121 29) 45),(R (R Z7421 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4859,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,(R (R Z5859 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u108 Z2217 108),Z6528,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z165,Z3434,Z7572,Z165⟩,⟨Z991,Z5089,Z991,Z991⟩,⟨(R u29 Z1566 29),Z6058,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6758,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3644,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1128,Z5342,Z1128,Z1128⟩,⟨Z1845,Z6210,Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z6909,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨Z1327,(R (R Z5606 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u39 Z1995 39),Z6352,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 (R u23 Z2807 23) 39),Z7239,(R u39 (R u23 Z2807 23) 39),(R u39 (R u23 Z2807 23) 39)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3261,(R (R Z7442 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R (R Z4933 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1460,Z5954,Z1460,Z1460⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6570,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z189,Z3491,Z7652,Z189⟩,⟨Z1007,Z5148,Z1007,Z1007⟩,⟨(R Z1631 u16 16),Z6096,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2412 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z363,Z3716,Z363,Z363⟩,⟨(R u23 Z1154 23),(R (R Z5380 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u108 Z1861 108),Z6252,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2604 113),Z7015,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z519,(R (R Z4749 u62 62) u126 126),Z519,Z519⟩,⟨Z1360,Z5662,Z1360,Z1360⟩,⟨(R Z2056 u56 56),Z6404,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2956,Z7287,Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R (R Z7463 u16 16) u80 80),Z88⟩,⟨Z894,(R (R Z4964 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1490 93),Z5986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6618,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z262,Z3543,Z7710,Z262⟩,⟨Z1029,Z5215,Z1029,Z1029⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R u108 Z2478 108),Z6817,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z392,Z3763,Z392,Z392⟩,⟨(R u23 Z1207 23),(R (R Z5439 u56 56) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1936,Z6292,Z1936,Z1936⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7073 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z555,Z4773,Z555,Z555⟩,⟨Z1391,Z5718,Z1391,Z1391⟩,⟨(R u109 Z2110 109),Z6442,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3026 124),Z7334,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R (R Z7488 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z932 u81 81),(R (R Z5019 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1508 29),Z6026,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6690,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z288,Z3596,Z7770,Z288⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5275 u62 62) u126 126),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6172,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2522,Z6847,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z6318 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2753,(R (R Z7188 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4811 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1415,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z1415,Z1415⟩,⟨(R u108 Z2173 108),Z6484,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),(R (R Z7426 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4874 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1448 124),Z5879,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2222 108),Z6538,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z173,Z3454,Z7585,Z173⟩,⟨Z995,Z5116,Z995,Z995⟩,⟨(R u93 Z1580 93),Z6066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6770,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3671,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1135,Z5353,Z1135,Z1135⟩,⟨(R u108 Z1849 108),Z6220,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2558 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,⟨Z1344,Z5616,Z1344,Z1344⟩,⟨(R u39 Z2002 39),Z6360,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7249,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3296 124),(R (R Z7448 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4940,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1472 29),Z5962,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2279 108),Z6584,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z193,Z3498,Z7664,Z193⟩,⟨Z1017,(R (R Z5163 u62 62) u126 126),Z1017,Z1017⟩,⟨(R Z1655 u80 80),Z6106,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6793,Z2435,Z2435⟩⟩,⟨⟨Z372,Z3733,Z372,Z372⟩,⟨(R u23 Z1165 23),(R (R Z5386 u56 56) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1867,Z6260,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z7054,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z533,Z4753,Z533,Z533⟩,⟨Z1369,(R (R Z5676 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2074,Z6412,Z2074,Z2074⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7296 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R (R Z7467 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z907 u17 17),Z4981,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1494 93),Z5994,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),Z6628,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z269,Z3572,Z7726,Z269⟩,⟨Z1033,(R (R Z5243 u56 56) u120 120),Z1033,Z1033⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,⟨(R u49 Z2492 49),Z6821,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3793,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1218,Z5448,Z1218,Z1218⟩,⟨Z1945,(R (R Z6300 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u124 Z2674 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z560,Z4784,Z560,Z560⟩,⟨Z1400,(R (R Z5734 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z6452,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3031 124),Z7345,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z139,Z3395,Z7497,Z139⟩,⟨(R u23 Z941 23),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u93 Z1529 93),Z6034,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6704,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z292,Z3615,Z7775,Z292⟩,⟨Z1106,(R (R Z5296 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1819,Z6180,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6854,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z471,Z3847,Z471,Z471⟩,⟨(R u93 Z1286 93),Z5493,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R Z6330 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7193 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u108 Z595 108),Z4831,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1421,(R (R Z5800 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u108 Z2178 108),Z6494,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7405 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3232,(R (R Z7432 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1452 124),(R (R Z5894 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2231,Z6552,Z2231,Z2231⟩⟩,⟨⟨Z179,Z3460,Z7622,Z179⟩,⟨Z999,(R (R Z5125 u62 62) u126 126),Z999,Z999⟩,⟨(R u93 Z1592 93),Z6078,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6780 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z3680,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1140,Z5363,Z1140,Z1140⟩,⟨(R u108 Z1853 108),(R (R Z6234 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2578 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z508,Z4733,Z508,Z508⟩,⟨Z1350,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z1350,Z1350⟩,⟨(R u39 Z2034 39),Z6378,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),Z7259,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3314 u120 120) u126 126),(R (R Z7453 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z767,(R (R Z4948 u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1477 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2283 108),Z6592,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z7691,(R u65 Z221 65)⟩,⟨Z1021,(R (R Z5181 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1712,(R (R Z6112 u16 16) u80 80),Z1712,Z1712⟩,⟨(R Z2459 u16 16),Z6800,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z379 u16 16),Z3739,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1171 23),(R (R Z5404 u56 56) u120 120),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u45 Z1880 45),Z6272,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2626,Z7063,Z2626,Z2626⟩⟩,⟨⟨Z539,Z4758,Z539,Z539⟩,⟨Z1380,(R (R Z5691 u62 62) u126 126),Z1380,Z1380⟩,⟨(R (R Z2080 u103 103) u120 120),Z6420,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R (R Z7478 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z922,Z4992,Z922,Z922⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6662,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z276,Z3579,Z7739,Z276⟩,⟨Z1037,(R (R Z5254 u56 56) u120 120),Z1037,Z1037⟩,⟨(R Z1762 u97 97),Z6152,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6830,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3799,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1241,Z5457,Z1241,Z1241⟩,⟨Z1954,(R (R Z6304 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2708 113),Z7105,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,Z4790,Z564,Z564⟩,⟨Z1407,(R (R Z5741 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2153,Z6460,Z2153,Z2153⟩,⟨Z3037,Z7362,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z148,Z3410,Z7516,Z148⟩,⟨Z972,Z5066,Z972,Z972⟩,⟨(R Z1552 u126 126),(R (R Z6042 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2333 45),Z6720,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z296,Z3620,Z296,Z296⟩,⟨Z1113,Z5316,Z1113,Z1113⟩,⟨Z1825,Z6190,Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z6859,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3852,Z483,Z483⟩,⟨(R u93 Z1299 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R (R Z6338 u16 16) u80 80),Z1976,Z1976⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7198 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z605,Z4839,Z605,Z605⟩,⟨Z1430,(R (R Z5813 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3257,(R (R Z7436 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z715,Z4911,Z715,Z715⟩,⟨Z1456,Z5939,Z1456,Z1456⟩,⟨(R u108 Z2270 108),Z6560,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z184,Z3465,Z7637,Z184⟩,⟨Z1003,Z5141,Z1003,Z1003⟩,⟨(R Z1627 u16 16),Z6088,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z356,Z3691,Z356,Z356⟩,⟨Z1145,Z5373,Z1145,Z1145⟩,⟨Z1857,Z6244,Z1857,Z1857⟩,⟨(R u49 Z2590 49),Z6951,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z4738,Z512,Z512⟩,⟨Z1356,Z5656,Z1356,Z1356⟩,⟨Z2041,Z6390,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7268,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,(R (R Z7458 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z4954,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),Z5978,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6608,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z244,Z3536,Z7699,Z244⟩,⟨Z1025,Z5196,Z1025,Z1025⟩,⟨(R Z1734 u33 33),Z6122,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u108 Z2467 108),Z6808,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z385,Z3759,Z385,Z385⟩,⟨(R u23 Z1202 23),(R (R Z5414 u56 56) u120 120),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6282,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7069 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z545,Z4768,Z545,Z545⟩,⟨Z1385,(R (R Z5704 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u45 Z2084 45),Z6434,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),(R (R Z7306 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3361,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z926,Z5005,Z926,Z926⟩,⟨(R u29 Z1502 29),Z6016,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6672,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z284,Z3589,Z7745,Z284⟩,⟨Z1041,(R (R Z5266 u62 62) u126 126),Z1041,Z1041⟩,⟨(R Z1789 u33 33),Z6160,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5469 u56 56) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1961,(R (R Z6312 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2720 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,Z4802,Z573,Z573⟩,⟨Z1411,(R (R Z5749 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z6472,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3044,Z7375,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z161,Z3422,Z7556,Z161⟩,⟨(R Z986 u81 81),Z5079,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1556 29),Z6050,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨Z1119,Z5322,Z1119,Z1119⟩,⟨Z1834,Z6198,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6873,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z492,Z3857,Z492,Z492⟩,⟨Z1318,(R (R Z5594 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u39 Z1987 39),(R (R Z6343 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2785 u126 126),Z7216,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4852,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1440,Z1440⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40066 ok40066)
