import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38077 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 130849265795080) (lf 90117)) (node (lf 1071961176664260774) (lf 138549404860512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 7084333445201925619756) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982748852) (lf 138001863180296) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 140748494503950) (lf 10134659219)) (node (lf 135802102669479) (lf 819754098697355316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 9297969756748374245422) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 81367081902100) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10551960982613777399822) (lf 107213927219244) (lf 1153040261929697302) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 6715389548831227346974) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 1116991671688069172) (lf 15638241477) (lf 15638241477)) (node (lf 3449251) (lf 1130522264866586662) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 105564055633984) (lf 17181376560) (lf 57727649128487)) (node (lf 13222035588) (lf 9372062969021915398174) (lf 13222035588) (lf 13222035588)) (node (lf 1135037413930598572) (lf 1135012667535917120) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440961) (lf 1098986071620747332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3539325) (lf 140748628738056) (lf 1597587)) (node (lf 1466419) (lf 783713207050420254) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 9371756731943835041836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113039213253971785714155574) (lf 17181138952) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 98966516703364) (lf 86866519416862) (lf 828744804740546580) (lf 98966516703364)) (node (lf 136901614297269) (lf 1135007172125491254) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338079) (lf 9298023799943902789678) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347516) (lf 1130538756333289492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 95662344003630) (lf 1062950678135930916) (lf 1466531)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 864791190456238134) (lf 7986798663) (lf 7986798663)) (node (lf 3326223) (lf 107762541953072) (lf 3326223) (lf 3326223))) (node (node (lf 127554691580068) (lf 1135014321366990912) (lf 140753461166128) (lf 127554691580068)) (node (lf 57730333745223) (lf 783718700582027304) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 139646433230920) (lf 16040911023) (lf 16040911023)) (node (lf 3457357) (lf 1098987171132375110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 95667981148206) (lf 891820483057057800) (lf 1105927)) (node (lf 11363716799950764785684) (lf 864783497901375528) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288981) (lf 9371810775139363586092) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 138004279394316) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 1135014319085289502) (lf 9002983966861419020308) (lf 118209782145171)) (node (lf 499739) (lf 10469769292) (lf 499739) (lf 499739)) (node (lf 843877) (lf 9371909855430677545006) (lf 843877) (lf 843877)) (node (lf 14093884496544365527102) (lf 1098963531296833558) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855906) (lf 98966985932852) (lf 140748628820006) (lf 8412526040113757855906)) (node (lf 1581121) (lf 819742000042917918) (lf 1581121) (lf 1581121)) (node (lf 8121032777) (lf 100062001266742) (lf 8121032777) (lf 8121032777)) (node (lf 3227941) (lf 17181138992) (lf 3227941) (lf 3227941))) (node (node (lf 1417261) (lf 5637767235) (lf 140753327554668) (lf 1417261)) (node (lf 15772246155) (lf 864783492264230952) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 1135043453861691468) (lf 16443662515) (lf 16443662515)) (node (lf 3318163) (lf 140751985139800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899020807) (lf 117658213859395) (lf 1062977062656868360) (lf 4899020807)) (node (lf 9002857884217955877012) (lf 963864888726962220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 9150548925446248644652) (lf 778315) (lf 778315)) (node (lf 141303956300021) (lf 108862053597198) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 153937533648916) (lf 92369916264488) (lf 1044917583901753366) (lf 153937533648916)) (node (lf 1564827) (lf 1135043456009207928) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 864790089333997620) (lf 1925283) (lf 1925283)) (node (lf 141304224751809) (lf 1130533259848810532) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127005875314855) (lf 100066497560630) (lf 1153030367398641702) (lf 127005875314855)) (node (lf 581699) (lf 86867861667870) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 105558754033728) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 135252279214107) (lf 3375413) (lf 3375413))) (node (node (lf 1062952877763674276) (lf 136352529055828) (lf 9076770970644182138950) (lf 1062952877763674276)) (node (lf 1089988771729391762) (lf 963862685006004264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 1144050653250650208) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309929) (lf 1108015261108060268) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 972859988789870600) (lf 1138821)) (node (lf 1071961176664260774) (lf 139648916504672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 7895990184446622285868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511255) (lf 118757658394632) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 135247849455630) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 963869286773473332) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 819750794793762862) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 101165002088468) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302685) (lf 1144008874291871788) (lf 828753601907441700) (lf 1302685)) (node (lf 12685058221) (lf 774706003769131038) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 9150548929844295155764) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 1130533259983028262) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 107215269298240) (lf 140750642249776) (lf 57727112224777)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 138554371768492) (lf 5637767240) (lf 138554371768492) (lf 138554371768492)) (node (lf 3547567) (lf 140750642249755) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 118753161773064) (lf 1409359877)) (node (lf 12282405043) (lf 86871888166942) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 819749695819005996) (lf 1777753) (lf 1777753)) (node (lf 136905775538359) (lf 85222217662476) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838659603) (lf 107212987596830) (lf 828753600833699860) (lf 5838659603)) (node (lf 106115288703145) (lf 105563585937472) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 1135002771931070510) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 1130494776001740822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414891845003001860) (lf 95668451147822) (lf 1153029267752779812) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 810734799177547806) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 100060658991158) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 118757658394672) (lf 3424537) (lf 3424537))) (node (node (lf 1400875) (lf 13086851144) (lf 1044942878038360132) (lf 1400875)) (node (lf 48933166948361) (lf 7084360464600666636328) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976881) (lf 117653516222540) (lf 7449976881) (lf 7449976881)) (node (lf 3473749) (lf 140750777180230) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764803079) (lf 100066027659318) (lf 1107993268392067080) (lf 4764803079)) (node (lf 99517816152213) (lf 963862689703706664) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 94564443029548) (lf 8120967257) (lf 8120967257)) (node (lf 9150697582724241866934) (lf 134150821412876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 738672805482364950) (lf 118209782145159)) (node (lf 516123) (lf 117658213859412) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 9298276001523035996206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953151) (lf 90170355744804) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 98962489499700) (lf 1044936279760633894) (lf 1368103)) (node (lf 1441187619047702576) (lf 864777994706092062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835915945) (lf 9371909859828724056118) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 108864000450630) (lf 3227943) (lf 3227943))) (node (node (lf 59926672416781) (lf 10939531340) (lf 140753998643318) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 864783493874843688) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224480056519836713138) (lf 1117010363385823316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 1130533264412213352) (lf 3473761) (lf 3473761)))) (node (node (node (lf 111062084173963) (lf 10469769283) (lf 140753461166088) (lf 111062084173963)) (node (lf 65424633258007) (lf 1144008873822109740) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 1135001672419639340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300009) (lf 129752774836238) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 221203) (lf 1144006675268616232) (lf 140747555078166) (lf 221203)) (node (lf 2056371) (lf 6420223629252828135454) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 864790090944610356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304291885248) (lf 1130537657895387172) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 127005338427527) (lf 100062001127478) (lf 1153049059096592422) (lf 127005338427527)) (node (lf 1630403) (lf 86867861733406) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 1135012667535753280) (lf 8389501035) (lf 8389501035)) (node (lf 3408183) (lf 17181376667) (lf 3408183) (lf 3408183))) (node (node (lf 26941189349391) (lf 139648916504660) (lf 1153051260267364422) (lf 26941189349391)) (node (lf 48933972254741) (lf 963862685006069800) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 10401988616) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375473) (lf 1108016360619688046) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 891802890870751240) (lf 1138823)) (node (lf 35737416622121) (lf 1135043453861691459) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881943) (lf 6715425585324827770924) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440148023) (lf 129752774836232) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704687637) (lf 819741998096760862) (lf 972886377069330446) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1144013271868620852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 9297978763947629002798) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 1130511268542185492) (lf 1040507) (lf 1040507))) (node (node (lf 12886196380) (lf 819750800632234030) (lf 101166076002340) (lf 12886196380)) (node (lf 16980091053) (lf 6641611579735509680158) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1135006070466150452) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 1130537658029604902) (lf 3326217) (lf 3326217))) (node (node (lf 89464347790445215167578120) (lf 105559559241763) (lf 1044953867785797680) (lf 89464347790445215167578120)) (node (lf 98531217821732469624815622) (lf 7895981175048344272936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735143) (lf 136347495596104) (lf 8523735143) (lf 8523735143)) (node (lf 3293509) (lf 972886381565771846) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 117660831105059) (lf 107764488110088) (lf 2483134469)) (node (lf 16308953267) (lf 86871888363550) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 9297978762848117375020) (lf 5973401685) (lf 5973401685)) (node (lf 136905775440087) (lf 10402267148) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3691175943) (lf 89620801650718) (lf 1044916484390125588) (lf 3691175943)) (node (lf 864792845495992488) (lf 1135012669683630144) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826975) (lf 1116988373153185838) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345000124) (lf 138001058545686) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 1135002774548742190) (lf 1153051257985663012) (lf 125905692598437)) (node (lf 12953575583) (lf 810734800788160542) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 1135007169977581622) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 129752774836272) (lf 3359007) (lf 3359007))) (node (node (lf 3154468875) (lf 117660831105096) (lf 140750777417798) (lf 3154468875)) (node (lf 12101460469257547055112) (lf 9297969753449839362088) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1657385143260479536) (lf 139646433132620) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3408215) (lf 1130531064315183192) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 107215269888064) (lf 1062958370958917640) (lf 2617434119)) (node (lf 134702591025317) (lf 1144006674798854184) (lf 134702591025317) (lf 134702591025317)) (node (lf 16644776150) (lf 94564443062316) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393833) (lf 85222217662478) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870385950048390) (lf 819747502097350696) (lf 1153011674626949142) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 139648446742612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 819754093060210740) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 882795697320525860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88858040197222780681601030) (lf 1135006070465912884) (lf 7305793449980110340134) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 864777996316704798) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542568) (lf 9298276005921082507318) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375405) (lf 127555698122856) (lf 3375405) (lf 3375405))) (node (node (lf 90673421238059478307651596) (lf 139651063988300) (lf 1153030369411907652) (lf 90673421238059478307651596)) (node (lf 1958087) (lf 92364077596712) (lf 1958087) (lf 1958087)) (node (lf 68727329415253) (lf 138546787385428) (lf 68727329415253) (lf 68727329415253)) (node (lf 3162467) (lf 1130537662458789992) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9887797121270128132100) (lf 138548935098435) (lf 91262686642188) (lf 9887797121270128132100)) (node (lf 11437512784544503578662) (lf 95667981189166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 6715425586424339398702) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 138005084798990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1062950677196406806) (lf 1269899)) (node (lf 9224227824150015983770) (lf 756691603917439006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 98961684234292) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 91269867372582) (lf 3187075) (lf 3187075))) (node (node (lf 8486285992611741450374) (lf 1135007169977540662) (lf 107764488110128) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 963857188119035934) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501005) (lf 1116998268757901376) (lf 8389501005) (lf 8389501005)) (node (lf 3359035) (lf 972885282054144068) (lf 3359035) (lf 3359035))) (node (node (lf 25841409253391) (lf 117654187327555) (lf 1153052360986968152) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 9150548923247225389096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 90170355646472) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506545) (lf 1130538762775740532) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 101166210138120) (lf 1204363)) (node (lf 3288703017) (lf 1144052852273938499) (lf 3288703017) (lf 3288703017)) (node (lf 118211661586583) (lf 7896017206044386557996) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 134150821412872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85771907383428) (lf 864777994370547742) (lf 140753326931982) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 100066027798582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244316) (lf 864786791604420654) (lf 16913244316) (lf 16913244316)) (node (lf 2056435) (lf 1044920335634071572) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 864786790463569966) (lf 1044925280483147812) (lf 417827)) (node (lf 4362592311) (lf 783713202218582046) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 864791188845625398) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 12348424219) (lf 3162383) (lf 3162383))) (node (node (lf 128105521160359) (lf 1116998271643877440) (lf 1062977062656868400) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 7084333443002902364200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773485231) (lf 1117010363385823304) (lf 140203773485231) (lf 140203773485231)) (node (lf 3293511) (lf 1062958374113345606) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 92369916756008) (lf 129754720993288) (lf 11074183301)) (node (lf 33538661720085) (lf 774711505353801768) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401673) (lf 864785692092792876) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 107762541953036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371475) (lf 1116979577060089886) (lf 1062950677062189076) (lf 47830836371475)) (node (lf 1116998273120764072) (lf 10469769288) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1585320401457348696) (lf 1135002771931168814) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975227999) (lf 1044920335768289302) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 1044926379994775590) (lf 125906229502117)) (node (lf 17114325175) (lf 7084369466302363254814) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 100062001201206) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 134150821412912) (lf 3490079) (lf 3490079))) (node (node (lf 15772000427) (lf 136350381572168) (lf 140751985377368) (lf 15772000427)) (node (lf 7181279307) (lf 7896026211044618059816) (lf 7181279307) (lf 7181279307)) (node (lf 1990771) (lf 1144031961552699468) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 1130534362850115672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 10940022868) (lf 140750776483848) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 864785696924631084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 963864884029325356) (lf 761939) (lf 761939)) (node (lf 1693419988264583272) (lf 12349300750) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5972877333) (lf 92369916100648) (lf 1153012774138593302) (lf 5972877333)) (node (lf 1548443) (lf 1144031963566293078) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 819754094670823476) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 972867689868099620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059377319) (lf 864791194952532022) (lf 8781532975879558823974) (lf 100617059377319)) (node (lf 17248559289) (lf 86867861635102) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 963875879145504832) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 130854233006190) (lf 3408175) (lf 3408175))) (node (node (lf 103365704237220) (lf 6443139139) (lf 1153051260133146692) (lf 103365704237220)) (node (lf 1728595) (lf 1116985074618269736) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 1135024762163822678) (lf 66528306044981) (lf 66528306044981)) (node (lf 3309923) (lf 140754334580840) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1215988393071165446) (lf 139651064234110) (lf 140751984590860) (lf 1215988393071165446)) (node (lf 93696104730988573316399126) (lf 95667981385774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 810743596075876398) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 698140415546802196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 94568939356204) (lf 1153029266813255702) (lf 1302559)) (node (lf 8389140541) (lf 9297915704756752678942) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1135006070465953844) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 882796796832153638) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 1144021519950659638) (lf 129754720993328) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1116979577060327454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 9150548936441364922432) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522875) (lf 1062957274601717828) (lf 3522875) (lf 3522875))) (node (node (lf 91277957943850287122169870) (lf 1144031961552699459) (lf 1153052362329145452) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1134999473396383784) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 16844718088) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3277173) (lf 3221323784) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286731) (lf 3277175) (lf 101165002031112) (lf 286731)) (node (lf 130853629149350) (lf 138546787385411) (lf 130853629149350) (lf 130853629149350)) (node (lf 103367511432038939215151174) (lf 783720897994670124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 108862053597192) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 783715955963707422) (lf 972868784883023886) (lf 12013707411)) (node (lf 135802102669463) (lf 864790094971142196) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 9371756733043346669614) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 85222083657748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572064459407374) (lf 1116987276527599660) (lf 1153049058022850582) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 7084324430306089467934) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 1135006070465986612) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 1044926383417786406) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 105558217089088) (lf 891820483057057840) (lf 57727112241161)) (node (lf 125357547602052) (lf 9372080983420424912926) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307833233580) (lf 1144019866924875840) (lf 130307833233580) (lf 130307833233580)) (node (lf 3473729) (lf 1130537660042870852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 12348424200) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 810734804814692382) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 7084369473998944649260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113039213249465437307715638) (lf 17181925384) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1237015) (lf 107212987531294) (lf 738671705970737172) (lf 1237015)) (node (lf 106115288719529) (lf 1144014371380248630) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523604055) (lf 9371810776238875213870) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 140754333892628) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 107214061273134) (lf 1098979475154960420) (lf 1351717)) (node (lf 4228309023) (lf 9371729702649489375262) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 9150449851752004452406) (lf 7986798631) (lf 7986798631)) (node (lf 3391763) (lf 138001863180336) (lf 3391763) (lf 3391763))) (node (node (lf 1044936279962468516) (lf 1144019869408149568) (lf 140753863868464) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 9297942731852075089960) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 1135043453861691464) (lf 17114718383) (lf 17114718383)) (node (lf 3490125) (lf 1130537660177088582) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006706695) (lf 107214061928494) (lf 972885277557686280) (lf 1006706695)) (node (lf 11363716796102272647188) (lf 92369446305832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973385289) (lf 94563100852268) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363734) (lf 129752774836236) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985488007) (lf 1144003926154002462) (lf 1153040261795479572) (lf 100615985488007)) (node (lf 1007677) (lf 136349911810124) (lf 1007677) (lf 1007677)) (node (lf 942183) (lf 1116988373153349678) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 140754333909014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 963869282075574307) (lf 882806693175001126) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 9150404802561591132190) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8121032745) (lf 963870382258569270) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 17181925424) (lf 3309861) (lf 3309861))) (node (node (lf 26941055131685) (lf 13086916684) (lf 140753461772398) (lf 26941055131685)) (node (lf 59928551710789) (lf 864783492532666408) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 1144050653250650188) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 140751984877656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899282953) (lf 117660831678550) (lf 1099005860212703240) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 94568469757996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007711) (lf 9298122878036193493036) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 118757658394638) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 153937533648904) (lf 107213658783784) (lf 1062931982679670806) (lf 153937533648904)) (node (lf 2056383) (lf 1144050655263965304) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 864790089602433076) (lf 1990851) (lf 1990851)) (node (lf 141304291885304) (lf 1071946881670430756) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127004935774343) (lf 963877534855512118) (lf 8560262118987189125158) (lf 127004935774343)) (node (lf 614467) (lf 1116979577060163614) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 963875879145537600) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 135252279517302) (lf 3391797) (lf 3391797))) (node (node (lf 129754989961380) (lf 138549404860500) (lf 1153040265150922822) (lf 129754989961380)) (node (lf 64327135158341) (lf 92365419806760) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 1144052852273938528) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3359083) (lf 140754334613612) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 140747554865160) (lf 1204357)) (node (lf 26941189365801) (lf 139646433230915) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748167) (lf 783720899605282860) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 138003205521416) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 810734798842003486) (lf 17180262414) (lf 1220629)) (node (lf 105015642742935) (lf 98966516269108) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 7896026214343152943150) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360888) (lf 101165472841748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953313437) (lf 1144021519279570988) (lf 7231871364596804927524) (lf 12953313437)) (node (lf 12685058205) (lf 9150359766565317345310) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 9298122882434240004148) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 1071947981182058534) (lf 3211529) (lf 3211529))) (node (node (lf 57727649128457) (lf 963875879145439267) (lf 1044943972181000240) (lf 57727649128457)) (node (lf 12027736550504451858498) (lf 7084324435803647606824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1957999) (lf 6443073608) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 140750642962500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 127550328537096) (lf 2483101701)) (node (lf 12148170899) (lf 86871888199710) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 7896026213243641315372) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672231) (lf 90170355646476) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2080563207) (lf 963857187447791646) (lf 9002758786880050085908) (lf 2080563207)) (node (lf 136902151184565) (lf 963875883843240000) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587351) (lf 95663149383726) (lf 17114587351) (lf 17114587351)) (node (lf 141304224653533) (lf 85222217875478) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 95663954616366) (lf 7969885242734605287460) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 810734799445983262) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 963870381587365942) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 138003205521456) (lf 3473689) (lf 3473689))) (node (node (lf 3154485291) (lf 5637734435) (lf 140750643200068) (lf 3154485291)) (node (lf 57729259970569) (lf 810740296735686696) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944113) (lf 6443139148) (lf 7449944113) (lf 7449944113)) (node (lf 3490133) (lf 140750776918086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1543626759) (lf 107214598799414) (lf 140750642249736) (lf 1543626759)) (node (lf 134702322573477) (lf 92369446502440) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 1135001672419442732) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957162926262) (lf 135250333057036) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819742003734659206) (lf 783718697226534947) (lf 828752501456273430) (lf 819742003734659206)) (node (lf 1007679) (lf 10469769300) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 9372062977818008420398) (lf 1892581) (lf 1892581)) (node (lf 141304358887647) (lf 137999715532836) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 30239724216359) (lf 107214464090164) (lf 1098979475289178150) (lf 30239724216359)) (node (lf 175926223028272) (lf 864777994974527518) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835899561) (lf 1116992771199860790) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 138001998348358) (lf 3309863) (lf 3309863))) (node (node (lf 59926403915789) (lf 6443073603) (lf 7969885260326791331908) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 9150449844055423057960) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1135024762163740756) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 1071984265065775208) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217674763) (lf 13087506528) (lf 972859988789870604) (lf 42334217674763)) (node (lf 65425170161703) (lf 810743600907714606) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827037) (lf 1144008871808598060) (lf 1827037) (lf 1827037)) (node (lf 141303956299993) (lf 130852286480398) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1286299) (lf 1144021519011135528) (lf 891813891356016662) (lf 1286299)) (node (lf 1400987) (lf 6715371534432717832222) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 9150449850652492824628) (lf 1876069) (lf 1876069)) (node (lf 141304291852480) (lf 1107975678689460260) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 127005875298439) (lf 107214598307894) (lf 8781713119864653971494) (lf 127005875298439)) (node (lf 1663171) (lf 1116979577060229150) (lf 1663171) (lf 1663171)) (node (lf 7315742797) (lf 1144019866924712000) (lf 7315742797) (lf 7315742797)) (node (lf 3424567) (lf 17181925560) (lf 3424567) (lf 3424567))) (node (node (lf 26941189316623) (lf 139646433132611) (lf 8707908156658962727000) (lf 26941189316623)) (node (lf 64327403610133) (lf 92365419872296) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320629) (lf 16844439560) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408241) (lf 1130538762373087342) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 972867685371379720) (lf 1204359)) (node (lf 3288719401) (lf 1144050655733727352) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 7084360466799689891884) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260759) (lf 138004547862536) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626131) (lf 878301993499017246) (lf 1044953867785797646) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 864791194482769974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 9371765740242601426990) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 891797948303196180) (lf 1007723) (lf 1007723))) (node (node (lf 303139) (lf 878301994572759086) (lf 882795691481890852) (lf 303139)) (node (lf 16980091037) (lf 6715398556030482104350) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1144013269855109172) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 1130538757541249062) (lf 3178765) (lf 3178765))) (node (node (lf 10920940892388331913224) (lf 105564055797824) (lf 1062968266563715120) (lf 10920940892388331913224)) (node (lf 12027736550504384708614) (lf 774711501327269928) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927727) (lf 138546787287112) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 1130522267014070342) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 89620802142238) (lf 108863999754248) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 1116979579476443166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 9371765739143089799212) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440055) (lf 16844718092) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5838659591) (lf 86867861594142) (lf 1098959680723877908) (lf 5838659591)) (node (lf 1116998273120780468) (lf 1144019868938387520) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114587295) (lf 1135002771931103278) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513899808129212) (lf 882790749182656534) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517145063557) (lf 1135002771931029550) (lf 101166210220070) (lf 99517145063557)) (node (lf 17114341567) (lf 9150395795362336374814) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 1144014369366540342) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 138004547862576) (lf 3408159) (lf 3408159))) (node (node (lf 7181033515) (lf 10939531336) (lf 1044953873154637912) (lf 7181033515)) (node (lf 12101532535098123534344) (lf 9371756729744811786280) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 202317522370608) (lf 117654187327564) (lf 202317522370608) (lf 202317522370608)) (node (lf 3424599) (lf 1062968269717995608) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 13087506504) (lf 1071965570347876360) (lf 4764917767)) (node (lf 134702591025301) (lf 783720903631814700) (lf 134702591025301) (lf 134702591025301)) (node (lf 16644776150) (lf 1116987273641558060) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393817) (lf 90170355646478) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870386419851398) (lf 864783498371137576) (lf 747680004737122326) (lf 963870386419851398)) (node (lf 1564861) (lf 117658213941334) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 819754093328646196) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106302) (lf 1130511269615927332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811084653856798556166) (lf 1144013272338382900) (lf 7969876236634862157862) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 9150449838557864919070) (lf 17248559295) (lf 17248559295)) (node (lf 1117020816129425576) (lf 9372080996614564446262) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391789) (lf 138004280049768) (lf 3391789) (lf 3391789))) (node (node (lf 90673421238059478307602444) (lf 117653516222531) (lf 8560262135479863541828) (lf 90673421238059478307602444)) (node (lf 1958111) (lf 92364614467624) (lf 1958111) (lf 1958111)) (node (lf 68727329415221) (lf 139646433230932) (lf 68727329415221) (lf 68727329415221)) (node (lf 3195235) (lf 1108013062084804712) (lf 3195235) (lf 3195235)))) (node (node (node (lf 25840603750411) (lf 138551552606332) (lf 12348424204) (lf 25840603750411)) (node (lf 11437512784544503578646) (lf 95667981221934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 7084360467899201519662) (lf 1810587) (lf 1810587)) (node (lf 136905775325369) (lf 135250333057038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14832345237) (lf 819749701120606252) (lf 1098979474215436310) (lf 14832345237)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 963869282075738164) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 137999849750566) (lf 3195139) (lf 3195139))) (node (node (lf 8486322021408760414342) (lf 1135014320695902262) (lf 108863999754288) (lf 8486322021408760414342)) (node (lf 42336097181701) (lf 9150548917749667250206) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389500973) (lf 1135012667535818816) (lf 8389500973) (lf 8389500973)) (node (lf 3391803) (lf 1130522266879852612) (lf 3391803) (lf 3391803))) (node (node (lf 61026049777679) (lf 117660831187030) (lf 1153055659521900632) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 9298122875837170237480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 91269867290632) (lf 136905641205941) (lf 136905641205941)) (node (lf 3178869) (lf 140754334679156) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 882796790993436680) (lf 1335435)) (node (lf 4362477613) (lf 1144052856904466556) (lf 4362477613) (lf 4362477613)) (node (lf 135804116066455) (lf 810742497369554988) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213253971786519593046) (lf 138005084798984) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 98966516703378) (lf 878307491057238046) (lf 140753461166094) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 963870386285101110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7896071250339426730030) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1130531059751780372) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 878307492130979886) (lf 140748494602276) (lf 1351843)) (node (lf 4362592303) (lf 7895990176750040891422) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 864791189114060854) (lf 7986864231) (lf 7986864231)) (node (lf 3211535) (lf 12349300784) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 1116998268757762112) (lf 140753058463792) (lf 128105521160357)) (node (lf 48933166964805) (lf 783718698971414568) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 1135024762163740744) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 1130533262130511942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 94568940011564) (lf 134152767569928) (lf 13221666949)) (node (lf 64324987297813) (lf 783718704608559144) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 7896071249239915102252) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323415) (lf 108862053597196) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832447049751) (lf 1116999920575774750) (lf 1098979474081218580) (lf 47832447049751)) (node (lf 516157) (lf 139648446742600) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 963865984212058158) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529118) (lf 1130531059885998102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692565637) (lf 864790088797028387) (lf 1062940778772693030) (lf 125905692565637)) (node (lf 12819226783) (lf 819741998432305182) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1116992771199696950) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 138005084799024) (lf 3522847) (lf 3522847))) (node (node (lf 11745452171) (lf 136352529055816) (lf 1062977067757174888) (lf 11745452171)) (node (lf 5167996939) (lf 819747497601056808) (lf 5167996939) (lf 5167996939)) (node (lf 7986913395) (lf 136347495694412) (lf 7986913395) (lf 7986913395)) (node (lf 3391835) (lf 1130537661385048152) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 10469670979) (lf 1044953867785797640) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 94568469561388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 94564443127852) (lf 761931) (lf 761931)) (node (lf 1693419988264583256) (lf 16845832206) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972877321) (lf 963862690173468712) (lf 101165136478230) (lf 5972877321)) (node (lf 2056381) (lf 136349911810144) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 9150404814656219037748) (lf 1892515) (lf 1892515)) (node (lf 141304359002361) (lf 1130522264732368932) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 96218610196615) (lf 864791188510081078) (lf 9076680881059448520742) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 1144001175227007006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 109412288176133265261412394) (lf 105559559307328) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457327) (lf 138004682702958) (lf 3457327) (lf 3457327))) (node (node (lf 1062952877763674276) (lf 13087014996) (lf 8560262136579375169606) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1134999473396187176) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 1144031961552781398) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342691) (lf 1071986464089030764) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1215997189164187654) (lf 756694358199435294) (lf 101165002031118) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 1116988375569465390) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 7896017207143898185774) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 1130485979774369812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551816850382935736334) (lf 107213927055404) (lf 8560262110191096102934) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 9371702681051725103134) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 98961684267060) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1130511269750145062) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 105557948629027) (lf 130854232637488) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1134993975838244894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 9298122889031309770816) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 1130533261996294212) (lf 3350935) (lf 3350935))) (node (node (lf 91277957943850287122137102) (lf 136350381572192) (lf 1153055660864077932) (lf 91277957943850287122137102)) (node (lf 65426915254343) (lf 1144006672785342504) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982863540) (lf 12349300744) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3309941) (lf 108856348885000) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309943) (lf 82466593488904) (lf 77978150488493595035746308)) (node (lf 130854635823274) (lf 138551552344160) (lf 130854635823274) (lf 130854635823274)) (node (lf 103366625961301253300994070) (lf 783720898263105580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440377431) (lf 138001997414408) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14161191059) (lf 783713201077731358) (lf 140748628738062) (lf 14161191059)) (node (lf 100617327796375) (lf 98966516072500) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 7084369475098456277038) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 81372115238932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12819095703) (lf 1135001675037114412) (lf 1153051257046138902) (lf 12819095703)) (node (lf 12953559197) (lf 774706002426953758) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 98962489638964) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1130531060959739942) (lf 3547567) (lf 3547567))) (node (node (lf 26940786647049) (lf 105564055699520) (lf 1044942872669356080) (lf 26940786647049)) (node (lf 125357547602052) (lf 6420241649148895789096) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371817644) (lf 9372062987713613070400) (lf 138554371817644) (lf 138554371817644)) (node (lf 3506497) (lf 1107993270875504708) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3383707) (lf 107756703318024) (lf 1089541)) (node (lf 3691405331) (lf 819742004069449758) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 819749695013699628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672243) (lf 10401988620) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 2080563219) (lf 89620801552414) (lf 8560027921910960783380) (lf 2080563219)) (node (lf 136902151184567) (lf 105563585839168) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 95663149350958) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050138345532) (lf 738675561106538518) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 107214061338670) (lf 1107986674409717796) (lf 29140078370853)) (node (lf 8523341879) (lf 6715425577628246376478) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 9298023804341949300790) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 108862053597232) (lf 3375385) (lf 3375385))) (node (node (lf 127555698237606) (lf 1144019866924638272) (lf 140753998102576) (lf 127555698237606)) (node (lf 57729259986953) (lf 9371729708147047514152) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 1144050653250650184) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391829) (lf 1107994370387132486) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 98966986522676) (lf 1044942872669356040) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 92369446338600) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8120901717) (lf 94563637723180) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968363702) (lf 138004547862540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171532423) (lf 1144001175226966046) (lf 9003074038853966594068) (lf 118208171532423)) (node (lf 516147) (lf 138548935098444) (lf 516147) (lf 516147)) (node (lf 843843) (lf 1135002771931267118) (lf 843843) (lf 843843)) (node (lf 141304358953199) (lf 747687708499165220) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526037914533249156) (lf 98962489376803) (lf 891813892429758502) (lf 8412526037914533249156)) (node (lf 1441187619047702576) (lf 9297978755151535980574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047028777) (lf 9150548930943806783542) (lf 7047028777) (lf 7047028777)) (node (lf 3162407) (lf 107764488822852) (lf 3162407) (lf 3162407))) (node (node (lf 26941055082509) (lf 117653516156995) (lf 1108019661100728436) (lf 26941055082509)) (node (lf 42336231399437) (lf 864783493069537320) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 1144052852273938508) (lf 16577880243) (lf 16577880243)) (node (lf 3408225) (lf 140754334449752) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 10469769251) (lf 140753058463752) (lf 9740205152082650513412)) (node (lf 1499191) (lf 1116987276057837612) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 9371909854331165917228) (lf 778267) (lf 778267)) (node (lf 136905775554777) (lf 127553751547918) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 153937533632520) (lf 1116985077504344104) (lf 1098960780235505686) (lf 153937533632520)) (node (lf 1466539) (lf 1144052854287220860) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 864790090139303988) (lf 1990819) (lf 1990819)) (node (lf 1157564759124410560) (lf 1130534359360454692) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 100617059360903) (lf 100062001020963) (lf 8781623047872106397734) (lf 100617059360903)) (node (lf 680003) (lf 1134993975838081054) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 105559559340096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424565) (lf 135252279255158) (lf 3424565) (lf 3424565))) (node (node (lf 1433647) (lf 138546787287107) (lf 8707908146763358076998) (lf 1433647)) (node (lf 51133264076869) (lf 1116985074618302504) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582389300) (lf 9372081032898448162936) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3391851) (lf 1099009161364930670) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 90163174998024) (lf 1335429)) (node (lf 35737416622125) (lf 139651063988320) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748119) (lf 9297942734051098345516) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440279127) (lf 127553751547912) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 3556941843) (lf 878300893987373086) (lf 17181376526) (lf 3556941843)) (node (lf 135802505322663) (lf 1116991674104348724) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 819750796135940142) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 138001058529300) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1581215) (lf 810743593928343587) (lf 7969741127546529169444) (lf 1581215)) (node (lf 16980091061) (lf 9297933719155262193694) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 9371909858729212428340) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 1130534359494672422) (lf 3227913) (lf 3227913))) (node (node (lf 10920688686960707141640) (lf 963875879145463872) (lf 1062958370958917680) (lf 10920688686960707141640)) (node (lf 12027664485213765386246) (lf 774711499716657192) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523735147) (lf 117653516222536) (lf 8523735147) (lf 8523735147)) (node (lf 3195205) (lf 140750642700356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 129749620228104) (lf 4630585349)) (node (lf 16308936883) (lf 86871888265246) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 819749696624312364) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204444672215) (lf 137999715434508) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3691241495) (lf 963877533244899358) (lf 101165002260500) (lf 3691241495)) (node (lf 136901614280873) (lf 105563586035776) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967038111) (lf 963865983540887598) (lf 14967038111) (lf 14967038111)) (node (lf 139104664527069) (lf 101165472858134) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413531813) (lf 107214061436974) (lf 8560262117887677497380) (lf 99517413531813)) (node (lf 12953575607) (lf 810734799982854174) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 100062001168438) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 127553751547952) (lf 3490073) (lf 3490073))) (node (node (lf 3020251147) (lf 5637734467) (lf 972886383511928902) (lf 3020251147)) (node (lf 57730333745161) (lf 810740298346299432) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726385) (lf 136347495596108) (lf 7315726385) (lf 7315726385)) (node (lf 3539285) (lf 140754334302278) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617368583) (lf 105564056289344) (lf 972886377069330440) (lf 2617368583)) (node (lf 134702859493557) (lf 1116985077034582056) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777878) (lf 94563637755948) (lf 1777878) (lf 1777878)) (node (lf 9372058511608756486326) (lf 17181138956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963857191810515078) (lf 783718705078321192) (lf 7969732112650693017622) (lf 963857191810515078)) (node (lf 417835) (lf 136349911810132) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 9372080992216517935150) (lf 1925349) (lf 1925349)) (node (lf 141304358887615) (lf 101166076878884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239321546759) (lf 1116991674574110772) (lf 1107986674543935526) (lf 30239321546759)) (node (lf 175926223011888) (lf 864777995511398430) (lf 175926223011888) (lf 175926223011888)) (node (lf 136355080093924) (lf 1135007169977778230) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326247) (lf 118759605100632) (lf 3326247) (lf 3326247))) (node (node (lf 90673421238059478307651620) (lf 13087014988) (lf 8560181070686570725444) (lf 90673421238059478307651620)) (node (lf 12249124504285601103884) (lf 9298023796645367906344) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66528306159701) (lf 1144031961552699476) (lf 66528306159701) (lf 66528306159701)) (node (lf 3514795) (lf 1130534363923857512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217674757) (lf 136350381867128) (lf 140747554865164) (lf 42334217674757)) (node (lf 65424633159703) (lf 819750800162471982) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 9372062976718496792620) (lf 1810643) (lf 1810643)) (node (lf 141303956299961) (lf 138004682096654) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302683) (lf 783720904101576748) (lf 972878684648833046) (lf 1302683)) (node (lf 2056363) (lf 7084306415907579953182) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 9298023803242437673012) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634752) (lf 140748495478820) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 6715398561535624495238) (lf 1116992774085738550) (lf 1153051258119880742) (lf 6715398561535624495238)) (node (lf 1728707) (lf 1134993975838146590) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 963875879145603136) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473719) (lf 891820488761327684) (lf 3473719) (lf 3473719))) (node (node (lf 61026184060967) (lf 139651063988308) (lf 1153049062452035672) (lf 61026184060967)) (node (lf 64327135043605) (lf 1134999473396285480) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 85222083428360) (lf 139104664576181) (lf 139104664576181)) (node (lf 3457393) (lf 140753461534830) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 140748494503944) (lf 1335431)) (node (lf 4362477615) (lf 1144050653250650179) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 810742496027377708) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260727) (lf 130852286480392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516339626117) (lf 864777994168983582) (lf 1071975465952673806) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 100066027700278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 864786790799114286) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 1130512368053829652) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 864786790262095907) (lf 891802890870849572) (lf 319523)) (node (lf 9298023808193998979228) (lf 7084333437505344225310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986815079) (lf 9298276004821570879540) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 140748629696550) (lf 3195149) (lf 3195149))) (node (node (lf 101716168335525) (lf 105559559266368) (lf 1071975465952673840) (lf 101716168335525)) (node (lf 15503909063) (lf 9297933724652820332584) (lf 15503909063) (lf 15503909063)) (node (lf 8523735087) (lf 139646433132616) (lf 8523735087) (lf 8523735087)) (node (lf 3211591) (lf 1044943975603830854) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 86871888125982) (lf 118759604551688) (lf 4630683653)) (node (lf 1482805) (lf 1134993977985957918) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 864785691287486508) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775308983) (lf 12349300748) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838921751) (lf 107212987695134) (lf 140747420860436) (lf 5838921751)) (node (lf 1116994424628740264) (lf 10469605448) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1585320401457348696) (lf 1144009971320061998) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9335178535360133824700) (lf 891797948437413910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 1144009973803499566) (lf 882796790993518630) (lf 125906229469349)) (node (lf 12819292335) (lf 9297969747952281223198) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 100061195894838) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 130852286480432) (lf 3440927) (lf 3440927))) (node (node (lf 11745468587) (lf 6443040835) (lf 1071975470918910040) (lf 11745468587)) (node (lf 12101532535098123517960) (lf 7084369471799921393704) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 202317522337840) (lf 1117010363385823308) (lf 202317522337840) (lf 202317522337840)) (node (lf 3490135) (lf 1130533263338471512) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 10940022860) (lf 1098987168514752520) (lf 4765048839)) (node (lf 103915996881045) (lf 810742501396086828) (lf 103915996881045) (lf 103915996881045)) (node (lf 2031833) (lf 1135001672419475500) (lf 2031833) (lf 2031833)) (node (lf 66528440295513) (lf 91269867290638) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7896026205551422750854) (lf 864783491928686632) (lf 828753600967917590) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1117010365802020950) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 819754093865517108) (lf 1925351) (lf 1925351)) (node (lf 9445881521099733975230) (lf 891802896575283236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120682653817520134) (lf 1144013269854871604) (lf 8560172046994641551398) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 9298023791147809767454) (lf 12953559225) (lf 12953559225)) (node (lf 136355080093864) (lf 105558217130048) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457325) (lf 129754721378412) (lf 3457325) (lf 3457325))) (node (node (lf 130303739125925) (lf 117660831105108) (lf 1153040265016705092) (lf 130303739125925)) (node (lf 16040681671) (lf 963862685005971496) (lf 16040681671) (lf 16040681671)) (node (lf 68727597867093) (lf 1144052852273938516) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228003) (lf 1130538761970434152) (lf 3228003) (lf 3228003)))) (node (node (node (lf 25840603750407) (lf 139648916750462) (lf 17181376524) (lf 25840603750407)) (node (lf 11437512780695877238806) (lf 95667981287470) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 810743595270570030) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 17181138958) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832607389) (lf 864785697394393132) (lf 140749837615126) (lf 14832607389)) (node (lf 4362575925) (lf 756691605259616286) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 98962489540660) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 101166211096614) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 1144014371850010678) (lf 118759604551728) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 9298122870339612098590) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 1144019866924777536) (lf 7315497005) (lf 7315497005)) (node (lf 3440955) (lf 1044942876092203076) (lf 3440955) (lf 3440955))) (node (node (lf 91277957943850287122169894) (lf 1135024762163740739) (lf 1153056759033544792) (lf 91277957943850287122169894)) (node (lf 102762974708232082422267924) (lf 9371909852132142661672) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461493) (lf 137999849668616) (lf 139104664461493) (lf 139104664461493)) (node (lf 3195253) (lf 140753998405750) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 891803990382395400) (lf 1597579)) (node (lf 4362477609) (lf 756691609286148126) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061571270) (lf 9150395803058917769260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113039213253971786519461942) (lf 135250333057032) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 98966046916740) (lf 86866250719262) (lf 140753998102542) (lf 98966046916740)) (node (lf 106115288719541) (lf 100066027896886) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 864786792409727022) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1062934734143586324) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 95662343831587) (lf 972878685588357156) (lf 1368227)) (node (lf 4362592287) (lf 783713203023888414) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 864791189650931766) (lf 7449927751) (lf 7449927751)) (node (lf 3244303) (lf 12349038640) (lf 3244303) (lf 3244303))) (node (node (lf 101166412513444) (lf 1135012670153392192) (lf 140753326932016) (lf 101166412513444)) (node (lf 57729259987013) (lf 783718699776720936) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 136347495694408) (lf 17114718439) (lf 17114718439)) (node (lf 3457353) (lf 1071965573368102982) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 94568469520428) (lf 135252279214088) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 810740302372831272) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332287332425) (lf 864785692898099244) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 118757658394636) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488019) (lf 1134996726899245086) (lf 140749837598740) (lf 100615985488019)) (node (lf 499763) (lf 10469670988) (lf 499763) (lf 499763)) (node (lf 193520556818520) (lf 9150548926545760272430) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529086) (lf 1062934734277804054) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436549) (lf 864790095440904244) (lf 1098969576328527910) (lf 125906229436549)) (node (lf 17114325167) (lf 819741998700740638) (lf 17114325167) (lf 17114325167)) (node (lf 7047274569) (lf 1135007169977614390) (lf 7047274569) (lf 7047274569)) (node (lf 3178789) (lf 135250333057072) (lf 3178789) (lf 3178789))) (node (node (lf 15772016811) (lf 138551552344136) (lf 140753059119208) (lf 15772016811)) (node (lf 1925323) (lf 9297978760649094119464) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 138546787385420) (lf 16577896691) (lf 16577896691)) (node (lf 3440987) (lf 1130538760896692312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 108862792450183) (lf 13087506516) (lf 1062968266563715080) (lf 108862792450183)) (node (lf 9002857885867424759956) (lf 94568469594156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1135001672419541036) (lf 761883) (lf 761883)) (node (lf 1693419988264484952) (lf 107762541953038) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5972860937) (lf 963877533915988008) (lf 882787994900496406) (lf 5972860937)) (node (lf 1564851) (lf 138548935098464) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 9297978767246163886132) (lf 1990891) (lf 1990891)) (node (lf 141304359002305) (lf 1044925283906158628) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005338443943) (lf 878307492667850806) (lf 1153029267886997542) (lf 127005338443943)) (node (lf 1597507) (lf 86867056361502) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 1135012667535720512) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 134152767889524) (lf 3244337) (lf 3244337))) (node (node (lf 129753983303844) (lf 136350381572180) (lf 8707836089169320017990) (lf 129753983303844)) (node (lf 16309215443) (lf 1144006672785145896) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300565) (lf 9298276023513268551766) (lf 68727329300565) (lf 68727329300565)) (node (lf 3178857) (lf 1130534364192292972) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543675923) (lf 774708756708950046) (lf 101165136265230) (lf 1543675923)) (node (lf 105015777091751) (lf 1135002774078980142) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 810743596881182766) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 747682760227078164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960965571011592206) (lf 94568939520044) (lf 8707836062781040951318) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 963869282075770932) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 891803996086911014) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 105564055601216) (lf 134152767569968) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 1144001175227203614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127590573) (lf 9371909865326282195008) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 1071964473856475204) (lf 3375425) (lf 3375425))) (node (node (lf 131403384971431) (lf 136347495694403) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 6641611587432091074604) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117027414004498612) (lf 16845832200) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3162487) (lf 118753161494536) (lf 3162487) (lf 3162487)))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 101165136265224) (lf 1106053)) (node (lf 130854635823270) (lf 139646433230883) (lf 130854635823270) (lf 130854635823270)) (node (lf 103367511432038939215151126) (lf 783720898799976492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440377399) (lf 118753161601032) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 12013723795) (lf 878297595452440606) (lf 118753161773070) (lf 12013723795)) (node (lf 135801968418983) (lf 98966516105268) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 819750794525327406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 137998641790996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581552459926) (lf 1135014320024813612) (lf 747687701318516772) (lf 999903581552459926)) (node (lf 16980123837) (lf 7895981169550786134046) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 963869282746941492) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 1062940781927301158) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128485) (lf 105558753960000) (lf 1062957271447273520) (lf 57727649128485)) (node (lf 125357547602052) (lf 6641602578033813061672) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135037413930598572) (lf 9372081002112122585152) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522881) (lf 1130538759554515012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3408255) (lf 108856349163528) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 864778000343236638) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 819749695282135084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 85222083428364) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691175955) (lf 86867056287774) (lf 747678905225494548) (lf 3691175955)) (node (lf 136901614297257) (lf 105563585871936) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523603999) (lf 95663954657326) (lf 8523603999) (lf 8523603999)) (node (lf 114852565098911132447113276) (lf 747682760361295894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 963877534318641198) (lf 140749837729828) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 7084360459103108497438) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 9371810780636921724982) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 138001997414448) (lf 3408153) (lf 3408153))) (node (node (lf 127555698237604) (lf 1144021520621748288) (lf 972885284000301124) (lf 127555698237604)) (node (lf 57730333745221) (lf 6715425583125804515368) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976937) (lf 1144052852273938504) (lf 7449976937) (lf 7449976937)) (node (lf 3424597) (lf 1130538759688732742) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 100066498150454) (lf 1062957271447273480) (lf 2617319431)) (node (lf 101716973740197) (lf 92369446404136) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 963864884029227052) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968232630) (lf 130852286480396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782210711) (lf 1144021518340046878) (lf 1153051256911921172) (lf 118209782210711)) (node (lf 516139) (lf 139648446742604) (lf 516139) (lf 516139)) (node (lf 843811) (lf 1144009971320225838) (lf 843811) (lf 843811)) (node (lf 141304358953183) (lf 1130494776941264932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526040113556504708) (lf 98966986031156) (lf 972878685722574886) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 9371765731446508404766) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751456828358694338600) (lf 9298122883533751631926) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 138001864130628) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416805) (lf 117660831105100) (lf 140753864425588) (lf 59926672416805)) (node (lf 59928551661581) (lf 7896071247040891846696) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 117654187327572) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 1062977065811017832) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006739467) (lf 10940022880) (lf 140753326931976) (lf 1006739467)) (node (lf 65424633258023) (lf 1135001674567352364) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 1116987273641721900) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 138004279394318) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 253979) (lf 1134999476013858856) (lf 1107967979624464406) (lf 253979)) (node (lf 1466523) (lf 6346436652957855711262) (lf 1466523) (lf 1466523)) (node (lf 1597603) (lf 7896071253637961613364) (lf 1597603) (lf 1597603)) (node (lf 1157564759124410560) (lf 1098968479434702884) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 127005875364007) (lf 100066497658934) (lf 1153040263003439142) (lf 127005875364007)) (node (lf 1614019) (lf 1144001175227039774) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1116998268757835840) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 138005219573878) (lf 3359031) (lf 3359031))) (node (node (lf 26941189349415) (lf 138551552344148) (lf 1153049061244076102) (lf 26941189349415)) (node (lf 64327403610181) (lf 1134999473396219944) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 10401972232) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3285391) (lf 1130537662861443182) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 101166075904008) (lf 1597573)) (node (lf 3288719405) (lf 1135043456478969976) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881991) (lf 9371729710346070769708) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440279095) (lf 138004279394312) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 3556941829) (lf 819744752982736926) (lf 140750642249742) (lf 3556941829)) (node (lf 135801968320663) (lf 1135006072613863476) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 9150404811357684154414) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 882790749048438804) (lf 1024123) (lf 1024123))) (node (node (lf 1581213) (lf 810743601377476654) (lf 1153012775078117412) (lf 1581213)) (node (lf 12684992669) (lf 9371720695450234617886) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 1116991671688233012) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 1098969578946330662) (lf 3293449) (lf 3293449))) (node (node (lf 10920940892388331929636) (lf 963877535526600768) (lf 140750776483888) (lf 10920940892388331929636)) (node (lf 12027736542807803314182) (lf 774711499985092648) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960495) (lf 6443139144) (lf 7449960495) (lf 7449960495)) (node (lf 3227973) (lf 140754334285892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 17180262408) (lf 1409392645)) (node (lf 12282388627) (lf 963857192145567774) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 9150404810258172526636) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204444672183) (lf 91269867290636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5838725143) (lf 86867861331998) (lf 972858889278455828) (lf 5838725143)) (node (lf 136902151184553) (lf 1116998271174115392) (lf 136902151184553) (lf 136902151184553)) (node (lf 2089183) (lf 95663954690094) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131196) (lf 101165137092630) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552453) (lf 1116988376039227438) (lf 1153040262869221412) (lf 95119098552453)) (node (lf 12953575599) (lf 7896017198347805163550) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 1116992771199664182) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 138004279394352) (lf 3522841) (lf 3522841))) (node (node (lf 7181017131) (lf 13086916680) (lf 1044943977549987910) (lf 7181017131)) (node (lf 12101532535098123534404) (lf 9150395800859894513704) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 202317522370664) (lf 138546787287116) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359063) (lf 1044953871208480856) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 105563585798208) (lf 1044943972181000200) (lf 4764852231)) (node (lf 101716973625493) (lf 1134999475544096808) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644776150) (lf 963864884029259820) (lf 16644776150) (lf 16644776150)) (node (lf 2039929) (lf 17181925388) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851410) (lf 819747494782369827) (lf 9076536757075279380502) (lf 963870386419851410)) (node (lf 1007659) (lf 138548935098452) (lf 1007659) (lf 1007659)) (node (lf 1990885) (lf 7084369478396991160372) (lf 1990885) (lf 1990885)) (node (lf 140204310388959) (lf 138001058660388) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 56628540203047) (lf 1135006073083625524) (lf 140749837746214) (lf 56628540203047)) (node (lf 12953575609) (lf 7896071241543333707806) (lf 12953575609) (lf 12953575609)) (node (lf 1117020816129425576) (lf 1144014369366736950) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457321) (lf 138003206307928) (lf 3457321) (lf 3457321))) (node (node (lf 90673421184014633310388236) (lf 139646433067075) (lf 8707755023276515573828) (lf 90673421184014633310388236)) (node (lf 1663175) (lf 9371810772940340330536) (lf 1663175) (lf 1663175)) (node (lf 66528306159669) (lf 136347495694420) (lf 66528306159669) (lf 66528306159669)) (node (lf 3539297) (lf 1099005862830047336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1206988890263601156) (lf 138549405122684) (lf 90163174998028) (lf 1206988890263601156)) (node (lf 11437260579116744491030) (lf 864786796436258862) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 9372080991117006307372) (lf 1810635) (lf 1810635)) (node (lf 136905775456473) (lf 134150821412878) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1044936278686892054) (lf 1269907)) (node (lf 2056347) (lf 756691603649003550) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 9371810779537410097204) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 140754334023716) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 1153052357631524902) (lf 8486322024707362447522)) (node (lf 1613893) (lf 1144001175227105310) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 105559559405632) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506487) (lf 1130512371275055172) (lf 3506487) (lf 3506487))) (node (node (lf 61026184060943) (lf 117658683703382) (lf 1153051261475323992) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 963862685677174824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028069) (lf 85222217662472) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 140754334629998) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 91262686642184) (lf 1597575)) (node (lf 35737416605737) (lf 1144052854756982908) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415255) (lf 810742496564248620) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975162423) (lf 138004682096648) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 810733704834072708) (lf 864780749256523806) (lf 140751984590862) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 100066027733046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353181) (lf 864786791067549742) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 1130522263658627092) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 864786796906020910) (lf 972867685371478052) (lf 352291)) (node (lf 1564735) (lf 783713201681711134) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 9372080995515052818484) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 140754334040102) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402149) (lf 107215269396544) (lf 140751984590896) (lf 128104447402149)) (node (lf 14430036103) (lf 6715398561528040243240) (lf 14430036103) (lf 14430036103)) (node (lf 17114718443) (lf 117654187327560) (lf 17114718443) (lf 17114718443)) (node (lf 3227975) (lf 1130531063107223622) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 107212988186654) (lf 127555697704968) (lf 4630814725)) (node (lf 64324987412517) (lf 1144001177240715294) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 864785691555921964) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 16845832204) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327059) (lf 1116982328389730334) (lf 972878684514615316) (lf 30238650327059)) (node (lf 1116998273120780456) (lf 10469670984) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1585320401457348696) (lf 95663954755630) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 972862741730230294) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1144021519413788718) (lf 972868784883105830) (lf 99517413499013)) (node (lf 12819292319) (lf 9371756724247253647390) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 963870381587398710) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 138004682096688) (lf 3473695) (lf 3473695))) (node (node (lf 11611234443) (lf 13087014984) (lf 1108004267937939544) (lf 11611234443)) (node (lf 1663051) (lf 819747495990444072) (lf 1663051) (lf 1663051)) (node (lf 202317388120112) (lf 1135024762163740748) (lf 202317388120112) (lf 202317388120112)) (node (lf 3539287) (lf 1071975468972752984) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 13087506508) (lf 1107994367903711240) (lf 11208417415)) (node (lf 134702322458773) (lf 819749700650844204) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1144008871808434220) (lf 778333) (lf 778333)) (node (lf 66528306077785) (lf 10402267150) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675913) (lf 92369916067880) (lf 9076545764274534137878) (lf 1543675913)) (node (lf 1548459) (lf 1135024764311535702) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 7896026217641687826484) (lf 1990887) (lf 1990887)) (node (lf 9445881521099197104318) (lf 1130512369127571492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120685952352403462) (lf 864791188308672547) (lf 8707745999584586399782) (lf 88859811120685952352403462)) (node (lf 17248559293) (lf 9371810767442782191646) (lf 17248559293) (lf 17248559293)) (node (lf 136355080077480) (lf 105558754000960) (lf 136355080077480) (lf 136355080077480)) (node (lf 3359023) (lf 138004548485228) (lf 3359023) (lf 3359023))) (node (node (lf 130304812884133) (lf 10939531348) (lf 1153049061109858372) (lf 130304812884133)) (node (lf 130856783528134) (lf 92365419773992) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727597867061) (lf 1117010363385905238) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260771) (lf 140753058881640) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9961448981879698046982) (lf 139648446742595) (lf 1044953867785797644) (lf 9961448981879698046982)) (node (lf 11437512784544503480342) (lf 963865988238589998) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 810743595539005486) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 17181925390) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990895282651873428) (lf 107213927022636) (lf 7969876227838769135638) (lf 990895282651873428)) (node (lf 4362575917) (lf 9150341752166807830558) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 1116991671688036404) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 138001058676774) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 1144014369366499382) (lf 127555697705008) (lf 1384489)) (node (lf 46734412128261) (lf 9371909846634584522782) (lf 46734412128261) (lf 46734412128261)) (node (lf 68726792429645) (lf 963875879816708160) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506491) (lf 1130531062973005892) (lf 3506491) (lf 3506491))) (node (node (lf 91277957880799342247591950) (lf 1135024766928781398) (lf 1153051262549065832) (lf 91277957880799342247591950)) (node (lf 102762974726248130400518164) (lf 1116985074618466344) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982863588) (lf 10402267144) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3228021) (lf 140754334695542) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 972868784883023880) (lf 1335443)) (node (lf 11215908654132681343016) (lf 774706007795662878) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8191327264458147414166) (lf 9297969755648862617644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113038991888536552793096246) (lf 138005219033096) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 810733704834072708) (lf 107212987498526) (lf 675621311187435540) (lf 810733704834072708)) (node (lf 101717107974313) (lf 1116992773615976502) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620447) (lf 9150449847353957941294) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 1071941933398343700) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 95668450951214) (lf 1044936279626416164) (lf 1400995)) (node (lf 8523358271) (lf 9150368773764572102686) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 7896071254737473241142) (lf 7449927719) (lf 7449927719)) (node (lf 3260687) (lf 16845832240) (lf 3260687) (lf 3260687))) (node (node (lf 1044936279962468516) (lf 1135012667535679552) (lf 1108016358136594480) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 7895990182247599030312) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 138546787385416) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391821) (lf 1130534361642156102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 107763146588293) (lf 95668451639342) (lf 17181376520) (lf 107763146588293)) (node (lf 11363716799950764785700) (lf 819747501627588648) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526963769429) (lf 9298023798844391161900) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310192311) (lf 127553751547916) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 1134993975838007326) (lf 8560262109091584475156) (lf 118208171532435)) (node (lf 499755) (lf 117658213859404) (lf 499755) (lf 499755)) (node (lf 193520556802136) (lf 9298122879135705120814) (lf 193520556802136) (lf 193520556802136)) (node (lf 14093884496544902398014) (lf 1071941933532561430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 1107976775717486630) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 7896026205547059920926) (lf 17114325151) (lf 17114325151)) (node (lf 7047258153) (lf 1144014369366573110) (lf 7047258153) (lf 7047258153)) (node (lf 3195173) (lf 138005219033136) (lf 3195173) (lf 3195173))) (node (node (lf 8633859947400709554314) (lf 139648916504648) (lf 1099008063799459948) (lf 8633859947400709554314)) (node (lf 1663115) (lf 9371765736944066543656) (lf 1663115) (lf 1663115)) (node (lf 16443662547) (lf 139646433230924) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 140751984590875) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2751537159) (lf 117658684194902) (lf 140751984590856) (lf 2751537159)) (node (lf 9002839869819446395028) (lf 94568469659692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 963864884700430380) (lf 778323) (lf 778323)) (node (lf 1693419988130267224) (lf 138001863180302) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 153933104447496) (lf 92365419511843) (lf 972859988790083606) (lf 153933104447496)) (node (lf 1564843) (lf 139648446742624) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 9371765743541136310324) (lf 1925315) (lf 1925315)) (node (lf 141304358969537) (lf 1062939682415673380) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 100616656707719) (lf 107214598111286) (lf 7969885243834116915238) (lf 100616656707719)) (node (lf 565315) (lf 963857187447865374) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1144019866924679232) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 138005085356148) (lf 3195187) (lf 3195187))) (node (node (lf 129754989961386) (lf 136347495596099) (lf 8781623065464292442182) (lf 129754989961386)) (node (lf 14430134419) (lf 92364614500392) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 1135043453861691488) (lf 68727329300533) (lf 68727329300533)) (node (lf 3211625) (lf 1099008061853302892) (lf 3211625) (lf 3211625)))) (node (node (node (lf 82814444134824463330082835) (lf 774706001822973982) (lf 140747554865166) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 1144009973333737518) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 9150395804158429397038) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 1130494775867523092) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613777399830) (lf 94564442988588) (lf 9002983967960930648086) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 6641602572536254922782) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 98962489573428) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 1130512369261789222) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663433) (lf 107215269199936) (lf 135252279214128) (lf 26940786663433)) (node (lf 15302435010) (lf 9298275992726942973982) (lf 15302435010) (lf 15302435010)) (node (lf 138554371817700) (lf 1116998268757999680) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408193) (lf 1130534361507938372) (lf 3408193) (lf 3408193))) (node (node (lf 104465350082726) (lf 136352529055840) (lf 104465350082726) (lf 104465350082726)) (node (lf 65426915254295) (lf 6715398563727063498796) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 107762541953032) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3211639) (lf 129749619949576) (lf 3211639) (lf 3211639)))))))
set_option maxRecDepth 524288 in
private def p38077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfa9b1c4fd26914d8608e9256a6bf200403d535d8c6a0a5a9adc30303b14d661c7935780f61c743cb534d88fa11dc20e478d8f1a204c02a934ca6ab0a0c15b535384a6026a9a8c52b25014d3e26c84db00454cd699a8798900b14741c74425884a1d323e9c62509d10a36024933a850f0a1c14682f08f23204c3e984c88c4714841b0870f08021e6431187c1100905ce08e81728df71bec3c847fd90221ff29a6c79525c94d2e2808384a69315742c15347850205ca9a2c35f005a0dea1c2c367070918862de86a90bed18760de82f089871884261861ca68700b4993438580760e129a0c1150a4a055294dc52d25354cfe0f58152a67b1e6499a8152a6770d8429083fb07214856003801724294ce6003801301314cde92c8794a66b1f043a5441189ba16921bcc02d06f11036208840d090d4cce9968546a663151c997c38f265b4b043ee532b83da054a994c58109ba17da993c35f09ee0f9c1bd53258e2210963bd879b071d0e361b0838c8847108c23a8424a64716f428584e8a6430fa41bd531f86ce4852028c26d00a11c3e290840107210a663e0870e852f0a5c16e8298a63b13fc33d8552a63713fc33e855280a3045402848018e921c76400871ca633002c00380caa62f001c06640518a3201440aa53158b7a199c32442638c5a18bc067425f84c60b5412f531381ce1a4424f832b0d7e481c07f525780b6495a30dc4c90c361f4c40987fea4c70cf493153118a021532987c2f905ea0bdc60f40d388e211ac19c86d4819f034c00980cea61b18bc94b4601863a128422d45fb8102025a2c4c601099e17ea2c2c589099a16123aac7ef0ea94c2e28b8546a613143c0a35307851e0a0c0cf53058aba1692981c5bd0bf14c0619a8290a5ff139401152fd8102033297dc4cb099a1692093c1130062072c09352f98102027297bc6970d2a1b9a97ad23b05e21714119464b8b7a17f2323c64709ae192a0bac53702e94bce19792668ef320bc16887890ef14bc613992ef90521dae405876aa5db14bc3628644870f0d9c2878386a5d71914321828f083d4ba6141841e8d9b1b3419785a48feb204c3fa52e7823e06dc01152d780924b5a972c525071f0d841c752e386c201541c847f98fce1fe2970c22905e14b7e16c82eb03b14b7608e853309d14b6e3a287088e7f019439f88130e151d76400875ca5b31d143ee52d786c20e3c3c9c0650f26204438452d5836a07fa969c3ef10361e9e40587a68b8713a434c85c3090d4b46293854ea59f0b443be88250ee14b36089924f0255205e18d83448dff205c37f87c50971202640d865b0e031c0440452cb85f21a82964c48f0d3d4b1e1af8378a58b0d841c552c38e7a4b064088792a57f044c09346a18d1e1a8234fc68f0d3d4af634782fd0d4116fe34c85bf090d4aee27783a70a8d4ae60408098a56f12cc19f86d688b7116c25c52b58d2e12ac31f86d4a4470b2c15d9222a567039c19180ad01fd4a4618d9290a5631a4430486baa55f0bfc2bc86a4a55b12ec22dc349079b1f2c3e6878487970f2c22d83cca42312542b89210a5570ccc36b52a9880e4a9e3d987348d670ef434d84af0b2e1b5c16f856481431a5435886b30b7a1414274409b8136002c05046f580760e02379c0050dea1bca952c4bb0d824a8e90287c28e53202c39452a1867a1b6294fc50106fd4a7628181970aa14a6e08e827f033205ca94cc4f1024d4a061b49280a52f0ce4369529584620bc2949c22905254a4617c8348a51f00ec04e46d98d2e1b62946c367070d4a2e1b3811b007a008a944c4d909960e1a3fdc50706fd1bee37d87faa50f39b473584868707143c01e8382a50b1f043c8528390261cfa940c4150731494604182f080d303c40344731a4a21cc2125c24b0a1a17042ff526da4da1cc293fc58b04091c1e398870724fb1f0c25d527b8a12160a93cc3d1040949de874835921b549d634b81750a6614dc36c52738a6e05ca938c087019549be04080caa4db20943e1526b825e0762934c4dd0bf1499e0da8204a4cb494c25d52638d2e12bc2d186d6a4c3047429c8174a4bf1b7c36d8d808f1f1e3c38bc8010e2d497636e86df1b81496e34a86b2a4b3204c3c652578a7205ca92ac7c30f5f20943d7475390321d4a929d20d0f89494641288148f6b1f343da47b38e021eca927c7910f821d0a926c30324711b4e34b86d2a4971e3440987dea493175c17e86a2a48f15742c052458fda16ca921c7651016206a920c1b50401155e294854c8aab15542658556904714bc32247ed904620943f447038e061fb291fd205102948f614d82e5041148ee08f812105e148e60da81dea46f150c2da52358632485a919d21b068d48c690d8344a45f04b418481d8a45b0904915c77f0ec720643b1522986d60db4243522787b6101a912c247243d483e90785b6a44715cc35252218452487e0da830905e1487604580e0a43748343bf52198e0e1ebc2035217844609ca90ac50b0709484e39e874590221d123e8c34d06951e1e1a287058e0a1e1a378c6f10fa213223adc7ef0eb51d5e4128756a42316cc352920f8fd6483640c8816a4171df4904c8250e61481e41687398f9a1ce2902c8251045480e16a8292a4030c240ed51ff86920d3641188250ef90d2e1a682bb069512fe07384a1063a03fa25ec4bf08ae12f28fec3190695) (ReplayFast.packedGroup 6 0x5ba3dac7b510591dee3bd881ea85314340a0542790361c0432f542583b2508e0dc857ea84300ec924541f807204faa0ec0a30c060a52a0dc15903fd506615182a50aa9505e2818140a82b050409f84cb000e05c2a09c4fb279950462808550a81f13fca03540d8a4a054a9bcc5fd0bee08a49bc540b8e7e4f329fad3f505e15026015873f27ed501e29386750a9d4dc61f69370a80b13742fe53ada75a04a2a01c06702a2500603b80b70de54f0601483a927814ffe3be8348a7cf00e49f353fd89fe066433e92d0a7f7015c13f8172a7f300e4286825702894fde27893cca7eb158c0df44cd89ba13342fe53f3804e010c03253f18102093c04e53ef832a495a207c7e105320192205c3cf081e102c24353ed849e025a98fc03b263d4fae01692d6a657147c99553e98d0e11529f3c19b0a064f961278144a7c7147c3ed53e189fe19d42a653db8a3e009c9ed53df804e4b5a9eec22905294f6e0f9806527b34b6c0a953d78d0e15529eac52b27a71a1c2a953bd80ae4ef29e8c53902e14f3e1fc8452a67b013499e53cd8062071495f53cb87f20e4a9e4c229066a0a529e3c46b08414f161849238a787140c0a153c187d20dea9dfc5270a994ef62968503277705cc0b881452442050a9dcc2df03bd4ede2878142a76b12a420e53b38a32060c0a953b18a4a01540f68824a75f0cdc14a53ad846a026a9b9c05326e54eae07c8110a7531f0c25c53a7865a0d6a9d2c4b90ebe1f129abc04f100a07bc9ab53a38a6e05c29d0c1bd09d14cc628b84ef26614e7e26a857ea73b12c4083539b814a1bca3c7c4f300ce00cc0e480710f1e4b1a9ccc519030220029cbc527272b13f42a7539386720bc29c8c5070afd4dde2de866126ed4e1696092e48fb315743ec537585aa0a429b8c4f706f54d7e2588337020d4cfe0f58152903314940f58818800b001403d533d80ce20060f58800a66b14a43388552800b1c740025323a66e0e42990c4b3020d3b5e76a8ed7090d48f619a923ca5d7482407f52b1809a07ac28c8152a55f4cd49a05203a4060d6a94cc68108a549d60279210904b209497252498a0e4a32911c66f0cf617242745211a5ca14940f58824900301ec4008152904b1e6c3a6815290334d7c0ab48138d024c421ccc5390731204617885630b49202e29b92ea90071a3c90847ef8a3a4cf2311c0530c451f9e08e92748fcb0e849ba47e380864dc23edc047267d1f661b393228e1f0d8438747d782264a623eac68f255d1f3624792228f97128c95840fb81ce03ea080c0e702011a9e34786a68257044c0954129822604a21bec35f06f9040e073810281ff039c07f40fd81ce03f20abc11502ad054608a815087230d841c84153822a054a35ec6910d791b0e34886c28d7f1a4435f46bb8d221aea3e0c68f24911a8e34786a287270d841c946a58d1e1a92360c6910d811e261d393208c431984310473b8f121cea397c7890e5d1eae3e687ca8f471f343d5477b8f9a1e8a396c7cd0e591bf63bd86fc8e431dec39047118ef61c4237cc7c10df11e663e087988f431fbc3d0479d8fde1e723a7c7ef0e9d1d9640587648f7b20643de475f90321d7a37bc8190ded01fe40c807e8f3f20643cf455b904a156a3b9c8250ee51d9e41287668f7f1f9c40142279026089a38ac8130e291bbe40886ee8ab71f8c2ad47bd8fca156a264c7db09911eee3ec84c88f731f5c26447778faa1322234c7bf08d11dd63de84688ee71ee4234475f8f7611a2168c77705a11c8e3ba82d08def1dcc16842278ebe089a03fc72300fd001637b80048ddf1bbc00246f98df2001237ec6fd00094ca6354850526514dae26e8580900b013c402534180aa4d02146c3a305194c2608d9308824f13d409352e580aa4b9237ac3670de94aae34b92aa8ff70d9c3fd529f86ce4a7a940c05925014a76296929c811303bc04445c98d3217220dfc11f037d1b4634b86d08dab1a5c36a46d78d2e1b5a0b8c11d02e105be08e816e81ef03ac07b41478236051a0a2c11b0289050608d81408287046c0a1416d823a05b21c0c3670701159634d85648d631a5435846af8d2a1aba1ccc369073108ce090823287c30db41f0413f823604fa083c0ed020d1ad634a86b486ff0d9c1bf527380ae49ca9b4c4af26d54cce29a9368a537015c94d52b586724ad295bc697256d498602d926087070d9c1c152d985ca0b7c149438b8a2e0d84999838a83c70e9c9c241558a32045496c815483bb077416b81e2a71f019c03d5321806a4c829c6c55d0afd488619a9220810f021c068474d8ef61d329c5c27b05e14dde2979376a713145c212538789564a829c2c0352576492c99052d9a5b2151a939c11d051e49ca9c1c47d084d4e0608e82810a6e05ba9a3c11d268d4dfe3e287a590321e92990c35f09de4c829b9c36126e54df608a81f302a50dee1af837aa6f704540aa5379861a0bc299ec115100a07cc99e53778d8a190a0bac057023a0a3c0ba46218a0a18821c7c517071d00060008064a6eb13b432b930aa4af047492b537387fa0e42995c11526550de61af84ef06f1495e13f9256a6e3146499f532f8a2e4cba9a3c537268d4dbe2ae936d8d5215fa9b5c5a325414d4602c9350a6d30da402c841b07314a9624f92a4a6cf13dc1f685e68e33204438c4771904a1dc416853658a9613a299fc11502fe)) (q (ReplayFast.packedGroup 6 0x3d64075818514714ff61e38b8e9eb3391c0bb81270e821c5c9fe803b1c2a3a7c07780eb01da035c7ac8ebf019653f61518110a7fb391c01280ed1efa0f1c6028b05090a11ec239848100e201cc943521185b20bac0ef80ef01d603c494585a91efa391c1e381c914b923e6296817091ef0f1c52e48ef85b20bac0ef80ef01e223dc9fe811b2a0a484401188ef11f20724a8448f985d603ac1708fdb11f2080478381ed108523e60cb85ab1f8d23be16c82eb03be4ff490888f705c223e47ed94fd040a23baa7ec1ef1cd123e616c82eb03be4ff490888f711f2542a9fec8f705b20bac0ef82e129fa0814a7c80ef01e223bca8588f91fb63b7c0f68f07023a008c26c817102ee4ff247cc8f9078e03bc078950f0046134c946950caa1f0d9ca86c5a91ef9542e72195098b52391aa7cd50929f2390aa84c1c503923b7aa80d50103de07ac7855501890a11ec23984811caa07b494354fd85b20bac0ef8f3129fa38c247bc2d905d6077c47b8f311c624844a7ecec9039603bc07888f9078e3c841b39501004548467188f3101de03c408d928b00463c841b483c71e4a26a41cf8df691ef0b6417581df01de0b8407888f729fa07fca84950b02364a2c01183692a1a38bc7128e391c760134908839f1bcd54360e4950f11dd542e17082d905d6077c47b81ff29fa03bc078950d0392542c477802306ce543e47c83c71df207ac72e550d9c5e389471581eb038e23baa85c2e105b20bac0ef88f703fe53f4a8581c909a623e41e3928d0b5a3dd2a85c1c911de138426d84d30b4a085447a88f9251a15341e386df1f15542647b95090392084c477550581de03c4a82550982ee38bc0bc81811c564f0c71f5507a5b60192a82c143023613440115503863a0d1a47cc0ef01e223e447d8022a9ff53fc0bc81851be553fe762817f1be153f616c82eb03be23dc07780f129fa008ca7f8f792a03134c94654ff9e0e046c76f81791c86504c39e874529fe0f447cc54ff8a4a0154a7f54fd85b20bac0ef88f71e0e390c1b383691ef23e64019852500aa53f476f81c509f605e495f873d0e8a53fe99f8e68a9fb3c1c1b48f990a4a0d9c7bc803309a2050c0bb8e11120f0e7c96b48f781de03c408e802306ce0da426889071c863de47cc803311ee3b7c0a18177032e38447e383ab29f7145c96b48f789a214cc0e288f71f8e4ff40bb8550a7fb0d9c7bc84fb00660da47cc8e11073e53f247bc3691f320d9c7bc839d11ed241ea7d81c711f653fc48385ad1c7d241e23981c711f653fc16c8571120e1ad49fe8e34a9ff071c1b3853305b211cc1e385ad1eea15c47c5890727c21ad2a7ec049281553ee268836906ce53ec0e488fb078e3b447b68143032e37fc7ba83a511ed53ee7158143032a38d2477c0ef01e223bc4768022a9f3071c71540fd815e03f2a7bc251028153d624792330d4953ce18c826f068e53c63b58780a9df047c08e81fea9db02fc0628022a9d7115421154e982c20682a73c1bb040953962f685f509d1538e24f9431254612e2a70c6070b9a196aa6fc49d093e35f2a6ec4d7099617f2a18c325286111de23e847708410afe08081d3a4da12e20e7c1d3057e073aa6dd2052972162c1eb538389524e0c1eb54d9893e12845ab54d786620cfc37554d586261ac2a69c3db08620fcaa47c497291d074617b820d03a153462d18202a99f0cf4103c62d09561b52101c20705be080aa66c62d26d11f5624686ff0fa907460d581d0a997056414b54c982b2531e96c8200828f140c0a344698e0a11a23b2c33d0dad1d562eb82ff0ae61a8440d881d0eca1d5411f434d869a1afaa62c5d70bb6364aa61c53702dd530624787c0a97f0f7c04454bd860e496aa41d483103552ee2ca94b98656129c36054b78a86197aa5ac7030b6d52ce25592aaa96345e4354917ca95f14240a154058a0a50142c1441189ae1042a56c4950d491de6348860b04461de435f54ab84fe015c9375445841e5112a54c6c3240e040aa53c4af2555529615e826ea947015c0b654a18a120502a4fc62f0da91da637b876904dd08fe10c8125039a0b3411f549d8b2a1af2a4dc223047d52660d58815103a1d5c3aa870303ea07340be85b0a92f122c21f84b4a863127ca18549587120f5aa49c43f07e552460d5820f03a11a9e2bc84950d4d523e189925aa91b12543ea548b859a070c11f440787b610bc20354898be21ac2a43c505269152162c586c0a9071e9c1f954818146101aa3fc3bf00d151f610a9180a8a7128ca29547b863e1afaa3cc2fd0bc21a8a3dac7b5080d20363d5880ca8eb06d42d19474a8ef06d4a3ac33d040951ce0968258a8e314b42a6546f8b2a1b02a36c12d033951ae91886a2a8d3028c14b5433894e50caa33c34528cb486c352477b8ef60f22a31d2ef0d7d51862a1865ca8bf0524138524385fa490c351545d8ed61cd2a2dc53302dd516690286c0a8af05ec89c54558e0a203aa29c6090d7d51262a19448a8a307642848144a89f084c0fa544d825a512c35481daa89704b412d5449842645daa23c14b04e151162ca92448edb1d6c3b65245a48a1b022dfc5bf0bf9490e9218240a8870984a20c2e503b550fe16f81daa87b159c1e4543b8926175435154398e0220a2a1bc6190d7d50d605a8272a8670c94a18c60b0d7d50be11b8770a85b088c3b8542b8a5a) (q (ReplayFast.packedGroup 6 0x138c97f414181e203bc0a0931d0046137c55a806109fa0bac16c8c17156e07642c14ab7a69e2adc2a7534f9e363ca41b48f2506ce3c8423d84810cfa19c479c8f3d083a0f9c1fd89d4a63b050455a806102360b6417581d909c213f423985810a9a4c74358867d1e354c763418f1a956b03bc078934e8283018427e82eb05b205040bb8df7156a3ca447784d50b06076401c931ca7a70ea4385870924b24b049a1828d1e72198c79e4ab5828205dc9eb8f1a920f13542c3414182823c844838f291bee0ea40308e3105d60b6455a803903b24f4c385925926863ce42c294198d523d029e9d3f31cad2ad64838ab4a63b0374741490782823c84012931d0a2214ac79289071bed4f060228064a63b018460bd31d0f3313f42a6414180c213f401e803b1d9237dc7418141182e1e6498e854ca4471574911854c8f333a0c6fb80ed0a2214b42958ef11e4a011c06b8eab1fc20fe498c826526821d2c3cc83929fc303bc07680cc91df13f42a8414182ee05ec78d8ef1253614b475593d301b23ca2030c8ef00c20504790803d1d9237dc60b8fe102ee06240bd8f2d1e363bc42808687262314b42a94fe185b20bac0ef88ef00c23cc471881411e42305c01e803b1d0600947f08f2d1d92049c3a182991bee4c449e08f2500920e9403253c1a5023f6a988cf2d1bee4c441d28f2507a2169c79a53119d92072c6fb80ef01da2e3406b94e901963aaa7f0c03d1d923cc471881270e7a1d1401d8e831bee03b47f093111e4a14b4778934101ae099498c8eaaa6234c4498ec6811e813f869a88fdb81ae3aaa60bc03b156b3a0c55a8df6828301847188f3111de0b6417581df09e60f1c60b81cb1d9200e46fb8e8302822ad606e8f28828300e47418df7004a03ac55a8fdb258e1e2c3a28fe10282143479c83ed15793f8601c8e831bee03bc076817701ae3aac78d9319019a065413284151de24d047924fdb87563cb4a0b8ab783363c6a55acdf700720b641738133027a2ad41d5839f1e5a3c9429593d5156e097255ac0eb1569305e0308e311e620f1c16c82eb03be542a55bc3a9263a3ca2038c0eb0135018603880611c2123de0c594fa80c301c416c82eb03be23bc47b8f79004a390c0308edf00722adc7e383ab03163a7473493f301ba1c247d9874525623c1c2d58fdb182e0f4496b8f98982f145428b8fe11f32104c1cc4ab79d3a3de40308edf182e2adc1cf83a91f323ecc295928101ae3af260bc50302ee05fc0a08f071eaa14b460b8172956f3de40308edf0a063a749e0870b0e12496496093711fbe2adc7cc92e51e0e065ca7b8f54956f140c2958ab70cf6154c0cd8f54956f3a747bc80eb1f660fa455b53c181ba035c0328fb31d7a01249a88f9880c30614a098743053201847cc8049073e0192030c18528261d0c14c873d0e3201849f98e6880c301841e88fdb1cd23d6603381ef00f523de012803d007653e476f8e111d3a061406e8fb301ae3af447b8fc70fae1cf43a280ef01da4c640668f5504ca105413f8f9926823c1a47bc0d71d7a03ac07693191eaa5064088407180e20b6417581df1bce072407588f711de3d640388de703920094a868dff007637b49e08de900ce3b62a88c04f1bd1501e0bb81871bf64f5c70653c189ea048c0e48127025605dca7f8187047637ec2998e0d263638625cac4ff0cf61532038cf5900e22e5496dc3d11c752e560388f5911de38942d68e3f0a4e4b6c5ca839f074638e471e93110d0239325cac0250b5a38fc02480650e161c2492c92830e8a2e549e081971c5e149499f4b959c5613d45ca53c1804a03bc078928b007238e471384f327824dc471e931d1c914b6e71f82d905d6077c0bb817f030a38bc7158e3502e6140c0a08c178542153a5cad4f9257e38aa038cf5911de01c45ca8c170b5a399260bc1c9004a019c2d68c171eea00f476e8185024e3b663a0871700dd305e1cf878e972b0f442d68f9490274b6c9f94071972a061427a93cd0e860a647ac88ef004a0f44038940b27e60124730407180e2061427a93cd0e7a1d142938c17073e0e8c4098f7126223f043418f4c902701240c2852710264f5c343819926223be4292933f1cb9204e7b488131e89305e23982d90d6a061427a93cd0e864a140e4802505d6077c7d08c171db24ff63408fa89db34c447b683c706fa314c2ea8c54982f3e8409182d905ce3e441d48f6d00760984749823b07d6305a038c18509ea4f343a087170a4e072401284ff1db201c4033854d0cfa396276cd29f078e149c9f08f8a972b3d640e482d905d6077c07780f11db22e549fe928b0336501ca85c0eb14b9501e1e38f44a7fb072416c82eb03be11cc0ce93fd0d6a3b9ca0383c7253e3b42a03cc551dda1a0c62985d518994ff627f867d277d2e5676c81c91eb20b6417581df27fa53fc5ca84ff280e3bb25cac2d908e61ad45ca53fd839223bc16c82eb03be03bc23980f1251600e428193fd29ee1ad45ca817f1df239f478783c707da31325cacb8f0ae22e529fec1c91dea3d140bf93fc9db33b640cb950a9db34a7476c478f878e1e3a76ccecd25363a949eb80db1db1543e1738481268e53dc2e44f5985d60b841028f58aa1b37fc01e8df0a42309fc98c4f5991de0b6417581df242216a47ac550b83323b3215fc4a1057d542607580ed02213d66a7c8ee31c2a) (ReplayFast.packedGroup 6 0x27e03082eb01de0b64078809f0e2a392494581d906dd39261e888f707560e9472448f79c060e746ff4715813e03540308e59075616ac3fd8f7c8c9708ec5c346218ff63db204fc0d50c42062c73988f7004e1c5404f94fb1c95027e38a862101aa027c73988f701e203bc08d8369004600e40c5864b0e121d1472885ab1cd61f8c785853925023a7c06b8ebe9ca316ac7db464b804e4fcc0328e63008a192c7284e4b8b563e7238ac62101aa39cc47b802700c214240c5855d1c960f44730806727e61c2c38a8583038201ba725c62101aa39cc73788f781e203bc94580d51c72392c723802d11ed39ce06a86210b5639cc7158e47005623de1e888f71c7539e61b78e389ce703542d586210316009c73980d50316121423d847309020f44771940900864a1a739d4fb0316121423d847309023b5ca0480431cc139be01388f68c43188472cce151c9716ac06a4ab780ce4d5a310cde701aa18840bb81811be637ec2998171268e4fec0f28de91c3a37bc033851500960f449ac8e028c43018471086211bfe379c1e88e030a2e392c55b8e1c9c9b0fe40664ab78aba2adc3288e190a0a4db2725c55d0a5e1b142d28de903ca019c714c04f26b12adea8893308f13061c9fb462181aa018417580ef05b203c494581d90b5638541b7c55d0a0e160a04fc0d500c20bac07782d901e2027c1b78de71bfe141c94581d91be2061c9fb85ab250638543ef855d0c42195c70c8e210d521602310c0f101de4a2c6f8818709e24c2c97f436f81aa062c1b786211c721e242d58f7d1f162adc38492c11c5239261e88f6c9c53145c14687e502823e147c083f926ed2ade9f98e5c8f13009c0c587df0fc24a0c14c93f700ca3b4406d8049008e3d147598f6d27de3be2310c0d50316018417580ef05b203ac078928b03b2188471584f100561e243ef9283025208d406d80dd1c52389c01d85fa8f1303c4077928b1c5613c42d5930b25b6391a310c5070c4203c4077928b0a0e16ac9a48ee28c43062c9fb94090b561d0c02482990b061e242ae8f9c86df03540c5806101de03c432b865506de4a2c55b86211c923b9ca0480431cdd2ade0c58e4b1dd650240218e728c4303c4077928b06ce062c3108e4d1dda50242d5804724210dbe7c08f8b0c423e1204fc0d500c2027c32b8655156e062c1b74ab79c3238843108e1c86df018406a809f0caa195c3278429005a39641b7878b258216ac55b8e7d0f1239e421d81409cf339e47d04e7d808e019255bc0d500c2027c2d586550cae145c55b4e7988f612047ce8fa51f523bf436285bd10152ade0308e7907a22ada72cc02d0caa195c277870b24b20dec2d5842f1cb2145c28c8ab706d23fd272cc5ab1cf21c2496081411cb22ada73ccfe91fda18847f24e598a6215741b485ab0e121d1438592591fea1f8c023815303ca169473a86c51ce505060248390813f027c0c58e590e160a6492c87e102824aea72cc09f031613bc1b792590fbe16ac98587891c764fcc730478987a2391c9f98e6a86df062c016836f0f124c9c73c8e3527e6396273cc0651cf2011c0758f0f26a639f273cc0650092036c07780f1023a39e40ca8ec11d2600fc9a74ec181d603b47604e7981d603b403280db009239e4760d4ab0136094c7604e799d26495c73c528581de03ac01c8098813f379c6fd8033013e05dc0c381811be237cc9428789264e37b49fc8e18a50b4d1c70e85150f164b042d58e150a664fec6f7937325fd027e04f85150a3238746f99347032a37c49fb8743250a050204fc03309de03bc075854703c61f7c6f6925925064c9ca098e191be2094c01c809ea69f0da401141418a32145c28a851302823fd470a92ff87a2380a7fad343156e3fd41e88fe49feb14149088fe926de3fd2908c5050b7a18847f68f151e73157496e4ab79f4a3ea43108fa082830da44dd8e031f4a3ea49a186611f41035678d80d502823cb403080ef01da2adc06680cb04ca09fc1418ef11e7a4d3c97f92111e7219549d6534f890210a423d841d06d23cf432a80ef01e24d3c011811b1d9213c40be93ad82aa011c6fb534f874e4ca69248f20956f2adc06a52ff875a37da908c1831bed2ade55b8eaa9fb7145432a8546956f036c6fb40d582823cb455b80d51bee06240c18ec91e363bc401c8e8301da48447ed40d582823cb497f80d51bee0eac1bf8f208c9703bc0768415019903560a08f2d156e3ce497f80251e5201846fb80d500ca192c78d4f3989de13c4790803d1d91192e385928324b200949948f3d0ce6192c790934f00723a0c9b88f390b7a09442fe534f804a03ac76493ad007d192e012803d00763b247418129046a08ec3258f38a6530a643f085150a8e193c3288f391e821aa417582d92652162409b81d881ab03bc0768049008e01147928ef11d56105406a827f1e354bfe55b80251e520504796806109d6132c28385091e424bfc01f8f2d1bee0eac76480eb269e1d0c9d6534f8532019402480451e4a4a0475552ff9d9206246fb4ab781de03c497f802309a22ada60bc17703123c6c9f28ec8956f3ca403092491e4203c407792ff00462adc60b8f3901d64c7474183ed10b94c7607780eb01314bfe03092491e42050479692ff075637da97fcf2d02363b2408e8ef102fa068446b4c17982e19fc78d4c17a83217da55bc0ef01e2)))) (q (q (ReplayFast.packedGroup 6 0x7646f881c51cf93b4602b8def07fa01041d0838d0f2a4a0c3c48df11d8306546fd4e9f8a6615742d280571bde0ff4020801705ce1204a2d8e9f071a1e5494180d91bda035470687891be214249fc92dd0c72172206ac55d0a660b8417384fd01aa4e5c96e862905293a7e1d08ec09ceb00947398df300ae37bc1fe842908f612041c4841f1bce019c0208e7502b605940b48e9f00f61c743cb83930a2e3b064778e0c9d3f0ff46f38df705d60b6407681df1c22072461580ad160d3a4e0e294af1be139f61b78dff073637bc1fe842908f612041c4841f188d39d6075842908f612041c4802500ae107c6f783fd14ed39ce6fb8025000e0bac07582e1029207ac0ff8e7302ee53fc0c08e0d1bf6140c9f381451bda094470c83eb14e939ce0128df70a4a379c0338041100139be316841c9cc703bc07580290f264fb47134e598a4a0e4a728c04d100138e671f81c51db9300e6018e389c9b121423d8473090238ec0e28ed69c931b6c3584c03838a3b4238ac2d908e615342a887150339087e2f485c881ab04740cc803e813f065c2a74043833237ea01fc4fd05ce12042ae939709d219f433885c8804b027c06a821f004a38fc7e58e0d180600fc7248f0302fe011c99587490e3a010a724c3691f9603bc078811d004600ec01c8f751dba0614a09873d0e32010e73280431eb100fe601809f004a383406a8e3f043e3f2c17580ef05b203ac17080f101da081473281ef1c9200fc94581d91dba07145c281a1034e53f4930403f81aa027c0128e0d18060bac10f82e1040a392471f8e651f960da407780f11ca23934781811d004600fc0ca8f509c9b019c0218e4c9ca3035404f80251c1a300c175821f05c208147248e3f1cca019c7e5804327a23c0c726c51f100139260bb817f27a23c0a601c09f004a300c7ca4e3d81de03ac01c93ec9807027c0128e0d043e3f2c71f80d518063dd41cf8ab71cc9300e3fd8060804b087c242847b004a14ac1eb402585d6087c16c802503b2018427e8c0311b9301e7178f0b1dfa2adc72a4c03823603bc0788369004604bc2a84ab5804e00b471c48dd890a11ec1eb4071a4d21602012c06109fa0b6423985830b0a135401286b100e21a0c2a6407180c2161423982d9004a1ac427e858309aa2ad410f80d505d603ac170807111ba08042a686e12a02300c537821b180a301c1b88f449807300c10d8c9480e30b64173802504b6018455a80f101de13f42c184df09c2008c038803e973b2e5471a8f491e8a3b3402484fb28152e560c28ecc8ebb19f40cc854e804b01842c286a901e203bc27e858309be1384011802509aa2ad407585510a9a2e540bb86630be21d7446e809b007d1d760308ab50eba087c06a8e3d1fd23c2c7358523173938f678a851f1cea2e7602187db173a1d2c03382991c7a38e41d48064973b010c4004ab589fa0dfa3aec0d5043e01846f385851bfe385427e82eb05c21d7446e8df3040207b46fd819b29ee4f9c70c8ded07da301c10c8b9c91bb0b64173852d032e153ca0b950502e617c401c82a104b91d7670a84fd05b211cc46e8ab50eba37c446e81c51bf611ec2408199268e4fec9eb8e1d1bde108470483ff17212ad66f881c51c2a0bac07582e11be608040f68a5291bb37c4288852d0a5637cca7f8e0303da0154a09921302a51d760bb8dfb0a9e1c56341867d0d61087e10f875d0e291e4e01580271c551d769b180608e870614a09471580c2087c1b7809f01aa38fc7068f750e2a1e4c76e94130e860a643ae93f31cc91d761cf875c8f2714249a447158aba05dc0bf81851e063b747a8811d0a661424a82950f001e13a210fc061013e035417582d903820764284871511ba392471f821f1f5e1e4c0bb817f1e063d4429993fb01b63ae23c9c1c10a121c5410f80f101de4a2c7ba835f004e1e4c1e88f950092396403281e50e121c649c78e648f273ebc7e9870d0ebb0f447ca470d80921e4c146421f804e03c4077928b1eea0f447ca8049043e144455a853300723c0c74c817f01ae019475c87091fc24b041fc8140843f0f447ca8049004e087c7e985210e1a05dc0bf8f0302e239940f2806726b11c36290804901de03b4032870925821c3c0a08e4d1d71087e1e88f9506be3944386821f06823f5c36286ea8e1b05dc0bf8f03268e3d4210fc049004e019472c870d03ca1d7410f4e59804e012403287090e324b043858e6525ae0e34972806700f2131c78186f302ea02e475c4e518ce63d42724c52700c2157416c82eb03b211ec1708e491cb2398c36a8e509cc7149c16c82eb03b201842ae8e631ca34a747284e6380c20b6417581d90a12157436d857e9cb3149c284854c9ca30bac17081ff0b493926293806105b20bac0ec85090a9a01842ae82d905d6076428484730cd2198c358857e91bb035404f806105b20bac0ec850901e203bc945811b1bfe383429383d11c92382446e8023007204bc6f6854f07d239447048e0301d611ec2408e1d083a0fec56448dd87a2003c7248e091c06149c284847b0902392c2a781451ca2387420e83fb11ba08744c782ab1bf539463388dfa9c97066c6fd4e498a4e39243cc471581e203bc94583d10e2a380c6ff8e0d0736149c2a68e091c931a0471047158e2a0e7c1d48f951f22149c9fe854c8e2b3db47ba83a30a4e15347b886811f15) (q (ReplayFast.packedGroup 6 0x7fc0208007007e01841e89249098e3c0c7628ef11c5e1bec77c44c7804a01042638f351f963b8c7238f7d0df70eaca0444c78f264b7c012804102a61d2c14c80650df607cc5c284c718060eac71c44c79e5a0eac79041538a3e4cac0a981f31cad02de012805b00b20104003803f016e06941e88383098e3cd47908ef11cae3cb471883ab27b5131e01f84c70fc639ac2d58e648fc7188c384874510021f8c9f18fca90033c0c2d58f0a898f0e0c26383ab1d6638f406b8e8e8df739941d58e5c898f3ae471e84c68c4701949f98e62816f02dc7968e31004a395c02d8ef1008200fc31193db07a23cd2311c3ab07063c821c3d2650d4902de012805b007e02dc1e89500816f0b8401282eb00b607fc0758a3a807f018401f80430c46009402d8043090a11ec1eb803f02ee188c29980b727f60e1c0c581851d723b742848025000e051412784c781ae3a621c3c03f1d563cb40c48ec90a1200940038c1701ae3a0a05bcf5103163c6a01fc1770086131c1c38529007e13f42a7866f016d131e1c3817709fa4cd21c3c387007f05dc021802500ae1bec01f802500b22372262cc071de10e1e1c384c502ee1552262c0430a5a1bec3418800870f0e1c0bb8025000e13f40a28043098a131c01f854f0542200417582e1040a05ba262c17709fa0e1c0128007028a005c021811b05d60b841738481052a131437d816f040a157427485eb0b911bee77a817f1e3513160bb9394870f05dc1c3852d098a37ec2638e20898b0e1c0bb84c51d922e542968eed098f13f41c644c58a5a13f40bb81851e363d041c6c6830a9d0e1ea7f8ef11d9205ec6fb40b79d5a036c7a640a78df64d9a030ce69016e3c1c0538c471ef2018400382eb05b20b8417383871d7a01647088f99074a3f1c9a592151d3a3f7c1c68edf03c2098411d8f3103fe07aca7c8bfc871b4d2c17582d9071a077c9db438d85d60b64173819b03be097498443879c22018400380d7263a3a7205bc0a7188e3de4030805b00ae3e647088ebd074a13147e340a7988e3de40308041000e0bac16c80ed070e384405b805b00ae39a47cc8ebd06c23cc40ef8e43004e4fcc033870b0e124b04263815f071a227459d80a70de5131e5c693b729f10e361b08041071a1bcc26392d6871b02e41c640b79cd23c1c708838700c202dc75e80591f3214947988e4310261f6a05bcf071c220e1c03080411e62390c0f5802727e6019c05b8708870f38441c38def1f8d0e1e6238f7900c2001c0c483871dbd37be030800702ee0bac16c8f3103be06149e18ede988f01847988df100ae384475e8def031606147e38edf188e3d526f7c0611be238440168f3100b63e646f7804100ca1c2c9418df30982145c7e3929d1dbe53e495f4df380c237c402d8f991bde4fac7084df19e6237bc03080411e0e3844016817f1be63e642928df09be73cc47838e1102fe00b46f78061008201647348ebd03d6019438480b700ce390a6f8ce692a0e1f6a6f7ce1107560e7c01683a91f8e3e647d98def1dbe13ec0308017000e379c7838edf02f6016475e8e6900823cc40f58e4300ce4f3405b873c9bdf140c7aa819b27a937b6285837e9bd3484c95f4de781de03c408e805b00451cfe27d80370e7e4afa262d34b0989311e9f384c581ae3a7213fc05704fe05b205bc1150e321d140a9815100ee131405b86ee91ef129c080481980725412400cf4102fe3c523cbd20b068d1e2679683a51e491c6e02d93d08c971dfc1a146238c463bc40c58f028c4705fc0c18f2c8b73129ca199207256500fe00a80170a4e00fa021c0431bd1035627e8015002e0b9c24085272445010e6f38df7004a010403380431c06016c6f980d52732383206acdf7004a010c701805b00b20b8417581ff1be607ac06a8dfb1bde379c00382d90c46206427e85b903b24f549f38e0901b237b22dcd3c30b71188e06a8df7004a010c701805b1be607ac17082eb03fe379c00382d903be38449e181c90b7353fc5c240d59bee010c70180d51c2216a41e88e1481ab16e406a84fd0086380c2958df7004a016c6f981eb00b237bc17082eb03fe0b642a68dfb033619c415381d91c3a09b45ff45b981aa37dc6f381c51c9637c206ac177004a010c7018df700b637cc6f380670082383428c8800808703543cb83611bce019c760802500ae37bc6f38df70082001c6f88e750062044c03e86ef0e7a1e240218e0c81ab37dc6238e091bce0bac16c80eb01aa07646f881c5280e28e206ac7971bee1c6c0f78e1503ca516c06a8e0d04ca14cc01280571bde311c70483891bce005c3258dff11ee1e3c708855d0a12169496e86b70b7218e43118e1c81ab009402b8007002e0bac16c93c301aa077a325cde71bee009400382eb05b203ac1739249267248540ef8e111bda38640e493b71be20984a03864a8e3700946f3871b0f2d20660e08e928e37015c6f7836100ce0104003807b0e36206473986f300fa39d698e8dec9ce700c40198df1070637fa40cc389098e044c9ac8df107064a7447b8e0c8f2f0e246f380671bee009402080ed1be601740f58525103201ec132871d019e1e5c9e54c47804a39cc6f980571bde0ff4214847b09020e2420f8de71bee0bac16c8e7503ca07bc70a8e7d03be38440e48c47088e317a73ec02500ae379c6fb82eb05b23a7c7688e0d032e) (ReplayFast.packedGroup 6 0x390e31e8e429d1f48ec9d082f09d074acc5184e7d863a0c645a04e73863639ca73cc14901a939d609681a09ce70c646464e6b845a0bc2734c4cf09961922732c2f1247606e42744e538612394a731c0570fcd39863cb92b29cbb06d41848027244a076272bc2cd03e9395609b81dc9ca7076c12382f09c9b12cc19f86d89c97124c2b986a49c8f167c2744e438c7213a271fc62f26d138f638283469c77162c95b4e39866e0bc271ac0bb094a03fa718c571295938be09a81a69c5706d49004e278b1607d20b3c4e90c66059c1494e2584521ef2319c6290c6613a2710c22104b9387611493ae9c3304b40d34e1586525112708c1852815383634892a482a70e740a94e0985f253d2701c48b292537fe17d948a9bf7065c9de4df7865251ba3c4c49d0f11018627680608ebb14b43ae40fd894a03f23dec30928951a4e026933e8ab71a4c2ad40e98d261ef203fc0e900fd089e08c8226956f129c55b4921864a2482386c30d0e1918862578620898314bc2604df380aa50326f8c49328f137be29594109bcf0ea49a14035806a4dc2353c2ff0d4d311e0c092b08e1f014c3874c17a4624af248ec4b11239301e1b48de69807125ca6a439980b60e625cec32b241248142538ab701fe180c0518420972b123425d4ab786561afa55ac159260124862519436869b128c18f8609069a0d2a48ec33b020d237624f84b8919f5334465c6ed24c5227618480eb244211c407b4825815a12fa409c0c726bd200695480fe84cf481436086bd08ca099c3b847ef894a02bc07f47e3842a205a3ecc691254a162c97947d389721e4e95186be8f1310ac9134743866a506a38cc31f0b2a0854922471589660cfc36a470d8be21aba37dc3092882096a311c2f9287518862ce862b0da1155e2cb84e8898b1c1c08044858c561f4a13bc33f264109d62828f3882a7145c01684ef02a64c2c222843b26460dea0a9c02d0fbe1f7492c92c106f603c6218814081ab09dc16282748173011c9d940b78826191a030c5150ca2151a021c4fb00c1009e013804280ef015405b4061806e155a02ec0550fdd00a601b84fb257d009e030805d0052237402e802706d202e46f38061249213f4295854d0aa201dc06a819b25be1c542c240d59e9a0ea47a2407785b20b84340868706b65422013c0d50172018402e84fd007e0bac07782e101e21bec01383690a56379c0ff854d07a2540448f80230082016417082eb03fe540448e892105ce019438587090e8a1c6403b81531c5e39547538f150c461a0c1488c8680ef121423d84730902391c785928728063afa013c47b004e11cc242848100c2017405c92491eda38ec06a86fb007e009402080650e164a0c3a18ed70e121c643a2835f05d60b84730802900ce3e74102815303de3bf403b819700ae232c9cd8eb480531884012402780ba131401380290f26389c9f38e348df7492455a462380ce5002262c06100ba00943108049007e0194384874501aa02e427e9249098a14b494e83890aa206645ce44c587121314a80940c8c43005400b84fd05d60b842ae852709d215442a686210b4a056c0ff462188f60b8417384810c4a1b549f085c88aaf4b1c92792be81ab018405c86211e4a188c02e92491e4213f401f80d51e5200b402480650e1a4f4c2ab8f3c81ab121423d802501aa0f5a311c39f2651188605c80610c42188c79483a92651188e0128e5706d202e46f38ef1008e017401f806101aa3cd40a981f30e921c749c78e308c43009472b83690172379c778804700ba00fc03086211e52035479a93db1c611886012805901b63aaa05cc007004902de292882480bb02dc0128041002e00fc03080b90a1201747ca8f251cc238ec033862127e61c243a2871925623bf403d81e503de3e742ae853325ba1574208857f0aba005400b82d908e6188c26080a08c4711ec17082e70902172435486d48c430eac1c18f6c80bb00940208007007e01741d2851727be145c1d2803f1c4a4c943118e34898f13bc963405d804a0104003803f00c23cb471f8e65004e131c03287090e8a017475c80571e060dbe29287da80bb01847968e651c7e009400384c7156e3f2c2ae8041007e009c0328709258202e428480b7002a005c16c847301461c3c02e8fd30a660dbc0f284c101424e32260c55d0d8a16921b7c061000e131c020803f004e01943848719271d02e605b8025008200fc03082eb05c203b496f87930c420194385870925064b0437d836106de07940ff8165040a015c0ad87891e5a3b7471f8e651d72044ca0581c500ce1bcc2608ae701720e423c4c361004a010401f879300ca1c2438c92c125be145c1c887891ca638ac752806700ee02e405d88cf0ddd1e260128041007e019438492c10a2e0e441b087190e16044c3c48e571c623aac03386f3017201da3c4c03f0a2e0184a0493eb1cf11bee7ca8f251c9a1f5c76a436f86de00fc3c98061016e1884a7d80250342058c02b8041007e1e4c03080b70c42019438492c10e164a0c00a8f2d1dba38fc7328eb92826502c55b870f1eea13e47e58fd30fb23f3a310c025000e131c7ca83ab0c41131e1d2839f24923dd21b7c0b711ba02dc3c9803f06de1e2479294fb1e590dbe05b806125be0dbc01f84c7170a3934601839f1735131e96f820f01d628e205bc02500b602dc0d082e105d6))) (q (ReplayFast.packedGroup 6 0x5643a18203288b0b94a225535866a056415195350e7220b455b94b90c06162ca63553585460cac25380ff014654d43a1553b867218bc36f86d4a4070cb436f862f24053cb619c8f2caa7337c46e9552d86461d9ca965537829207faa9ac2e515693b4619c862f0dbe3b42a99c2932a6305240fa552f82b24b643a1552d83fe0524137545f8c06517aa95c6df24c54bc6192861925e22482038c50500e154a618e8342aa4f0a140ff55258a060512a91d20911ed0b1e9028f4505ca3cf20fdc091159507de0fd82c703ed548628181dcaa3f48d4a788342aa3b1dfc7db4e35864638d2a20c33b2881517605d84a504e6517407f551b802206faa8cc4ff0bf1545e197835aaa2b061c0c29036aa27544c6f086111bb5544e30586191bad544617b81ccaa1f11140704e478b32391aa86c55f07ad542e18693db0d69542695c8142aa0f0c3400794e52a0b097401c825aaa031b7493154ff84b604d42c154fd894e0cac07f48f7865623daa7dcf450ef93f4e7e98d8f088a3672a7ac54329ea50eaa7cc34724163f3aa7bd4ab27b553d622285d5284d097e28184ff04bd53a605a80ad16e1535604580f6a95f162c10154ad89ba135432454ab8a0a160209ec095027a097aa4fc5370c913d567aa86c0a88b1b14a22549d837651faa49c1650405522e38185b0a90b12ac36c5481a8ba09baa3cc1892045050e12c93ef028551be6168c6b0b72319aa2bc6190d85514e11485f30bd6059a30ec69b0c39512e36282f1288b07f414945a18b361684274532989fa241c2a740c3a40a4ca4348832301ce482490282690ee206a410240bd818602f40115441923a50fea09943780ae07faa1ac25b00724ae2134c325094e2adc13480fe9cd71a64735541995b62a743058adea82708140ff853302e5392618685f11c9150462228dc69f03125c075948f1f02157495b540d8be21b6c601540b998610ec65d54098c2250d2a03c3df090d500e17b83489c4f052471354018e6a4ff639480e0a7ef172c04594d2939327244e6802280ff089403f4f7d8b963df27a2c4a7065648249028f44a7e70ce4a4f53ef84b2143412e53ed8c06109a9f5c455237138e61148e38a7c7096c17881230352073298ec4a508624c729efc73905a14f6e12d85091d714f5617f943a81bf1cd439480dea7a7110c1b883ef27a3119c1e453cd864632329e5c08501314ef6a29882d0e721fba133c3290eae099a9dbd43b15954ece18f8348a75f12b408353ad8c5e0a520fcc59503f14e862a085b6a7331b749a194a6a71f028c070527f8a4e49fa9c3c2ad0f794e06308937187b620062528800a687165c9a1536f8b76029a9abd3572232515c8155357a6ae060c0c49106a6db0f9c89a4f818d2a1c5495b84b30a5e3e029b3c30904ae03da9b1c16d22654d7ea1f835aa6b31a541848e5303b611cc12886b49f3b0c847ce52b1a05e45040bd911a848f0c2412392b0a6af40340be9016a6a7028c48e534f8a6616929a4c54322ed4d1e25786d70daa165c72153438b3a539299fc3090bea15f43574f4d8c06028c7a653358b2a29e2998c5b91afd45260c5817f22914ca62c594b8a64b172c12d532187ba189c2f58ebca63b0f6c4004f498656129c7a494b8a6134084817818120c94bfe1148290a5bf11541b891d4a5b711548cb52c7a16a035c87452b183aa0bc2954c17f17414a96902892088df11ac23783d6a517120c1eb5287a5a2153c93fc5290db149a617281d8a4af026412c524f8a9e4b4429486d29f23162c7c84557895e18842ab86d6a48b1294195892101763d22913c24905e148961848137012a0962911c2290c5e0a4a90ac52f08221912909c82d0e723f3a37dc1390df54846a2d94c30da5481e04582609d270cf474952018c5e1c527fac5670b6d3fb62518df69fd3204c2264fe58676487a7f0d48504053f7e21892269faf02b41394fd38896110c6e74fcf894e4aca7e5d38128b649840b68fc780ae4e0a7ccc2291e62488434c8f989f6f0c641a34edd89660cfc76e4fb38456020412c4f719ee235327d7c2f90d453ea631f86d89f4b05241014fa185ee298a7cec60b29393e661149221066a1a6c0b34e938b3e166474940d38db618bc06986b08c9717cc09a825e83a3074417b87530c953e5616f86d89f23180c36c4f8b82963dd27c2c60329013e0691480a09efb048c12d4f798c064da27bad133285645da7b8cbf9029633127b6c58b1eb3180c7264f559c7a20ba7a8c37107953d3655b8f49a40e03fa7a2cab7283a03fa7a0c1211d393cf693f94b89e6b1a6c0dc82f09e630c2409c85f304b5099e13381f49e5b18bc7684f298ae606ac0e64f2581a603da790c1390be6097a78dc4af0dad3c562e587bc9c7f38fc4654f0f81de08ac90f4f0b94f2052c5254f0780ae05c2781c4311b9d3bf62fb825c9df3024c04a80229de311ac07b4eed8b96196a775c31d0f2e1fba773c31b063a2c72771c55d03b53b7e18482e50492076276ec7e700ae041a76bc0b501c13b560a591329da312bc36a4ec9891248a2762c2e505ae0bac7474ec185ca0b5c12d4ebf9a8602bc5a04ebd845a1722053c0a700693ae612d825d0072050a75ac7030f053ace47e890109d13a9e2b98c509d4b12545604e9f8c5a4e1a2b2c3bd0ac93a7611580229d3317cc3454e938612487c91d822d09d1) (q (ReplayFast.packedGroup 6 0x10dc2248d789e7b48140da83351e7942c623685c8a14b0c9c07395e4a13f0c6c253821b05ea1cb68ff8df685070c7c18e8b7c807f00fc09fc10f151500fe087803f24c61cb41998283095e043436a8603027e0c0c1ad82b504c6081c75f909f2bbe084c874413f827e1cb401f926305060ccc15a95e0827f1cb401f9263095e4aac2cb810d06660a0c90886d50d2e081c30180cf1d7e427caef8213027e0d5486d413f8c06577c0678ebf0c06427c109835b1d56434c33892f521c204fc0be90c8a13f2bd45dd945717dd0a0e087803f095e4fcc95a872d24c6043419986d50c064294181835b0506292c51893cd28ba026c0fd844f213e150c85890bf0426502a84fccc31bae084c057909ea79b2b6c2a18add0bae1964403920914f22b4c9dbc3270fdd4296396803f095e4fcc52590a5060e4eda852c72d007e12bc9f98a4b256a4edca14945d013607ec2278adb0a86429485f812518be10bc62d53b795b62b743aa8a628edf082c3b75397a91620aa99ac14925a94bbe6019487291d3f2e2828582807f043c01f4e83a8524eda72bcfcf0e6e1d6c2ca82130296395c9e6403f807e2a2a3b7c1ab03e900fe01f8ade84f70cbc96a403f84f600fc54e82230e5a043451884a72b4202b43b7832f036a07fcac98e828edf2a741118a4b14f24cd4ae0821325de2b4c04d81fb215a3f2c85346c380ae107a13dc03f0e5a1a4453182fb1496049454e8223021a28c4ad095cf04f60cbc05695370ec207ec11e427b95be28c454e8a630d8629e201fca8b065a1cb43b78695060e56ec1ad95bf15be292c56d803f0a8609ec9cb8a78807f11ccaa5803eab7f1dbc183872d2852298ca74ca4b276f049410c911aa72f165410991a1272e466a3b7c72d276e0c0c3b753b7865a0434396955b29d22b7c5188a4b15ba2b6c17e85d72b7e06d4ab58815276d56fe56d854315be29e499a82132342466c8d184112a31543e0da81d8a9d31cb43b75419804a0bc23b7cadd1496298c09287550ede0a9456d53cd865602b4af3476f8ae656fa396c10f15160434a0c84af06661b5493195ed29d228c4396832727991cb63018a9d15b602b47eb876f159607ec396950eabc357841ad54e98c060ccc157820704c6552475f830321b6577c1078c2d29d22c22af6d2630546551caf0c3032bc157ae21d80af28021fbaaf4cdf7247e38c2a0cd4192837043c56f5419a836043c08682af05465064af455a7864a569c56d54199462484ca0c8ab6abd30a8c54e541ba836043c545810f15be04340878a31153a3f3c05687350e5207ec5658ab908860382af3d4811f9d579690487670ee203ec0f8826e8d87165425380e704460c94348820f2b3e06ac41387330d85506eaa3832d05ae0c14181941b2bc1578e91f86a4abc3460453195b3841e29e2361c7590d8656cc0fa52f58012002c0df92f484f706d4178827b03fd577e63e8b1d191a515c65d54e98446511c62f45d9860a176275fd4e91d7d569619195a4a48f13f4923557d8a1a17e2abcd57d2af23442abec5d72af954be153952eabbb14342ff53f5803208bc9fa464b855a192aaedc44f232d3e0619f80eb0d2e0c4c91d8f80abb30cfc900820701a1547e18c951eabaf048400f8015019a0a6aaeac57d0bde1abaae9c4ab0ec951761998307249e13fc27e86aea8af088ca23c32328b94bbe192861928ae4bbca2355d18296395ca2355cf81ce28c2ae6c5050bfd572e8ff8920ab930be46f8921b102d50e621d8fed0c12150ca1c865caa5b02b4a9655c7830645029cbd39725a213fc35755c580ae49c2ac9c7350292564aae1c0f727f20762ae0ca7902962a72163c335058d56fe8e094a1224d50a6a1494a10d5d037e19284a7015a037c07f55bd8c6a0332aadc32d2ab556ee183832d2ab956762b9959cab7307cc8a055b785ea0902adac03903b156ce13680feab630bd41a455af85f21a92ad6c1e704dd170e29a85c2ab57180c32d55a98122534aad3cfcf0c16569639a95a38ed63f5aad0c3230656353aacfc1ab05f61bdaacec5d70d413f5e1118fd6ab3714240d353bd86564ef2accd20d1c613d3619a81590656129c55a8f4d0525565e90686a1046f1d4c37b8237039956567538dbd0aea31a2753c5711d4d564e3b5826eab233edca7880d4ab1f0c442f486b0ab1b0c44178558b854e0a4aac4c1d90aba561e284857eab0b0ce425795770b2e1b62ac1c57b0afa390aac0c62f0db155fe091856703b950b6190942caafb1754682557b88763b5a2e0c5c10bf155e62ed8dd0aaef12bc2748e430b3a1b62aa4c3330dbe55222e3c5c707be08caabac08b047953e619594f8aae708c4149557182b20cd49204f55863e3d52a79c22329e553be19d94eeaadf1504ab6c371075d55ae9028f3caad3178424980912485559e2c586baaacb06d43a1556385ea5552a2bc4a328ad558617e8e30aabf046c08e819eaabb1b84aadc2a506b554ce16682212a6555663709548aaaf132c2d252f1816a4bc2a91d5230ef9555618f8346aaa70c6418f8d4eaaa302bc070554f894a376aaa6c5bd0c89552e2b394bcaa6f1d9c3b8826f035254daaa4c2af06b53ea619c8fa8aa8f0cb42ecc2a306b5173e2e785d9099155162ed8240aa8714ac2744e8585aa0a52740ce811d0a1bdaaa0c6db240153762de94dd0c8954fe0ac923caa7b) (ReplayFast.packedGroup 6 0x4c0e3319302ad1b0c7417a8223068642943be552785ca549ab45c8dd079b0f347db5689863e123cb3456878b2a3832b42c31d09424ab2b41c2ff0ae60e1a749c6971d255a062508386abfb0cd4afe567f815a5004959567ba6c21c6ca0f833525e60ae414a437d89f60df2971d2e320b247441d491e2a5c74b8c82f839f23a94b8e1cd83a320951f6e3ed86710cd219bc8dc903f074646c499992e28fb719c4334903f0cde19a433891b925c619c433487db266646c23edc6690ce20124b3d87db229d59ee33886630cd2471c93981972302449c27c802b1c2241d23edc6710cd21f6c3cd92e48fb714943a6908d0fb64602b3bc04702fe0192971c0db21e947ee29292e2808719a433786712372010c28086710cd259fa625c03702552fb68be83e722e1010e5f684fd0cd2010c6258d5d291e2a92625c0430a96140427e86630cde19a48fd8bdb2baa2f4c5c68c4b17a147ee10e86710cd24602625c57523f5010e33486710a0613f42808c4b2356470489385710ae6010a625c6690cde198c338850117da312cb1ec21d23014d7e1879238989746e4b1e8d569887127caf2947a97db13f428186710cc619bc3348bed1886312a951d031073640ca67cc4a109764a8c55b4c4bacea4d7cb3b8c4b04324b3467c8125222159deb3b9675088e110c6e8567780c640d2b1ed1ab07ce471a8fdd67b23f54b36180963d06b53a9e81c9179030a44823c9c49f0f25310eb3b84fd0a0619c433496810ae615c4753935f088e310a753d35f1d4d0df6966837cad0313f43388669238159de338866f0cd246e25f6c54b09fa19c433786692cee2fb29afc30326bd59fe81f83a9235559f60878098acef59dc2b891c0acef2f44b3b8be2acf747bc1f391d8acf315c48fd4bed8cc613f4334854b0ce219bc5f65677888e46e25f6d67517f22f6c8dc843d17d959d618386aeace7112425e4c1785ea086c2b98c16ace302b419195fea5e3088c9785523aa460d2ab37c49f2cdb0be418f966bacce12eab34c2f911ba599e71e87cea92f20247d743c3887e175424a868f07b61274a4b87c30f8a1e9490683ef0d461a7c16083c30ee5519617c821b0ae65194a0156658be258fab31c5b30e061f22b30c3472cbf502c3c2565d867a1b4ab2dc2f5068d520e36e92b4886b127421a84b8a30b37c42f09482a30746141d583a523055966245848f17d9488e1509222acaf0cec93341538092054aaeac3112ba93a962478ea48ebb13fc3ae42d985d6009c2b382d903bd1f6619587d8a933084ca4c4779864a1de2a26c309289908fe17d823e870f123c1c35655a26e060c8c85653888e11046ab46fb89fe1beaa2cc49f28b212e2b28d6390971593e18f831b0632324a8cac31f2bbd4256223844117a5420e8b29083212a07b48435165a2ca465489b564da91a2962b25c433136210ac4d74433886610f44ea5143a28605fc8185649893e128424e8b76ac8f0c743f7564580ae4bf2b21c2e503bd154eb058552a8af12a420f447588ea515ab00d6010975590629c84e8ac530cac70651af8892111c6d24bdf891a122c5ef518ba0620e748195185a30a0e7c8c551a9a3520e7c8d75623ac5245d2afdd5fb17a610ac5ea55fb887a10cc5f44381abf60e02826c1ed210540ae8e59043209a416a813d62320b6060480f5025a05640941ce9026ac7f0c3435a55e5abca20b23c9c79309755166a2c87c2ac7b0b74169825aac7712f4b1cc3cd069558d608d9634ac6f125c35a55f9863e38328edd1db1e3d38e60768e38a3b737f40c58f52a2934524afc51cba396474c1cf91daac6b047c0ed5633a396410c826c39d2099472e1d283ab239558c6246848b1ac132ae246848b195558bea468b20a767123c24589e69e830be49d9408986163be47a08088ac5b159c013562ba91a29f2b14d035031646cab13c0f324523be2b12c4ff0a06096a6c4c4411b11588e0bf818b22c5518e17b8b0c84f3518c13c562188822b42b0fc441086e35b26e5c441086e372a6eac4411ba9587687691b704da451a3d1c7a30f09586e246848b157957ee01e95fa9387123424589c2ac331234a715617861a539435a47d3893e1f4a8a4d1492c2e060480c5617a29240dab0ac30b1e82097412d811b1df105d60ba841cac270c9caff560b8236582ab08d28d001a13a2483c4cb120d39961848e64ac1f1dfc9068faeac1b123c2458aceac1704740ce5609864e325aa21c309288518e619c86392ae5581e1e38c42ac0b0bdc17c8a66ac0702ecaff5601a4da03faaffc4a103a603faafece430db14e4e34b8229272557ee184803b288557e68999023030645daafbc01f001a0262afac4490882111c6c855f3891e12345b255f185ee0be448255ef891e3ebaaf6c48f091a35a2af3d20925653a7618580eb24763a7417855e58f5612ea8b2c1ef03d645928cac1f3232951ae17c946a96d711242208b6aa90f0c6ca4355e1864e0c8c64255df85ee0d1aae0c62305f248caadfd20d2919564e250831d098909c618c8270aa9711242208d70aa6f0c9c15f488191462204a4688c0a90f0c64589545d891e12346d7c48b1b5d022607b802308da0222a2bc47d07ad3bf612e85bd1df940a686f902901ae42baa05c7ab0979372621b8449088237229e6c4490cb94bd68ba902301ba42b277ed3ef1df947fe24e8402a17f))))) (q (q (q (ReplayFast.packedGroup 6 0x3aec05c8f730eee3d1a05ccebb06f202e23bbc6852d590de634a869706b21ba205cce5f0eee1054001803d01721a5c34a91db2d262f745ed8bd70fbe123c24f92591c1a0aec1c396950b5a0de275dc4151fb239c47f185ad1e8539c634d86952b0d14d67f98f8f0a6a3a8a70fc03927c91dde72f8e1f09961ddc2d38eba86f337e41bc8f229cbf10547d88fd91cbe5ab270fc4151c3e3cac7388f131fb219dcb564f13816e3d6a738c03d02361a6434d84e9001e051420a8f131eb608d412784151ce2000c2d58e871e464dbc79d4f5b8b563c7a789c69b0d2a3c4c2bf8fc89e5710542848ebb0b4e3c4e2d48f2e9d7710547e485ab1e6539c632796ad1ccf3f643288ff29cbf1a147a94e1f882a3ec470f85090b4e3ed270fc69b0d2a169c2bf8fb49c171a6434a85f69bd72f742ca8b9a8e3f07b45cd441588f20e2401e85032d1e4a2a001c003082a0e0cb54871f0e3a5aba3bbc69b0d2a15fa38fc38300061054b548fad0e3b1a5434b86810dc5105620a80032d691b96b5b8e05073a380220ac003082a5acc702441580060eac1d296a48007000c03d841507063dda2e6d3f92d911056001838307a23dfc2d58f228007046c34c869b06d21054274853100060eac70b85ab1bf1105600183ab0829055e3a68156882b0f442848e130b4e385a001c07b0006383a03dc11b0a06550a001c3a906be00f47d88f53016e3f4427b819500063aec28c8fd526c23c1413682ed05c60f447e682091cce07cc0318b968007146417182e904ca0a6c1cc83d107f23f3408d874b0a123f242ac85191faa146c733803d0e36079475d8045016e3f442dd80030eee1c74b6640039faa3f3428d8e67007a1c6c0f28ebb008a0ba4001807b0e3e1efc30f80d70c9e3a6c127967a832b1054226403d8b9a00f40ca8f4b007a065478f803d032a5a7c01e81970dc9345e1e88f5a8e971a6c34c83692c81173601e81950b9a37f23a4c3fb2589173601e81970b9a1b960ca8f528b9b00f42e6869b0d32143c1b392dd032a3c7c2d58f5a8b9b0e94024803d032a05dc7a392892d2602e632796c080ef1a6434b85370c8500f60bb80770e9200f47798df507063bec05c8eff02a63c042e68f130ce61a5434b86e31e2d17360a98f01016e3c441d580610fbe1f7492c92c1006a1c3c73f8ea900724fc205cc3ab0b9a3c0405b8f110a323c4c03087df0fc2496414c80b88a331a6434b86730a3117361b4869b09060bbc23c84710236173478985c30a1216b478445cd875613bc01686990d2a145432a8fdb03c61f7c73f9259049e4c9caee8f10817300b401a8e7f0072093c04e808127823aa201ec749007a37e405c87dd0e8a311c6f54535873a00d2276c6990d2a1d2a05cc03d2d6201dc01e8df90e9205dc05c8e1b09da5a4c70285ab2d7113b632786511c3e13b471145198a6a104c32144ed8d321a5434b85ab1c2e1b94151882281d3195c95d40b9807a1d2428c807702ee1a6434a82512afa02dc705403d8e9200f405c83a5008e4e2205cc03d0e8a1f743a392590e9201dc0bb80b9070649d40748f231e56379c79d40e9ad3203a4263802d07560dec2d584451f720f447c944c79f06195c7b940e9ad220eb41d585ab2d7502e61c18077016e00f43a287dd0e921464b4c817701720eac2a3864f08a902e67918f6f07a216ac7bf403d808e1d240bb803d07560e941c18f231ede4cac1e88f7e816f1a6434a82510cfe55f201ec07724ea05dc03b8749007a02dc05c87e1053203a40bb80770e9200f405b8c471cbd03a6016967681735a640bb80472656311c28c937b04ca16b42a3864f1ce20184276802d06be02e410a81e702ee011c995851926f60454b3b870b0532496426380e9268913b634c86971f0e208c7bf40e98d2a1a5c2ed85d50b9a1eec1dc80e9104e3e746c382a91a2d02de28c804726f6099434b8f2309de49d479d92890a8e018432786571e7e3cac05b84ed1e4d4a26016840ea4eb1a6434a8e5184a25772276c6950d2e13b4985864f0dc63d0a3a5c2512af900f6b50803d25111d263a480770336383c7828f2f02ee000602392751f2e0f447e68e670a3e4cac3a58e510532000293ad2751ccd1d2603b819b1c1e3c140238f2f02ee0e0cb4d83d11f9a07b499587490e3a399cb66c07b00ce3902b65c66d1fb15b2606e8e9aad8f1a6434b86430c8a0fe413292aead8b18247fb52afa55e47eaaa1c69b0d320da4aa1532f874a012499756c38a56069203bc0771e8e5a84b5e8f530a925b06b568f6aad7f1a5434b93b18c9e1b8a03bc1a51bfa5afc7a5839f1dee05dc78f80770a4e4ec203bcf1f1dee05dc03b93b1a7623d6a03bc1770d361a5c2d281e500ed5afe34d869902360da4b5e8f530a06550ab5ec53b03495aee7c98f731f7214c4b5056b987a2385a705c64f2576382ab5bc3a507563dbab5ac3832d355ace1ce96b187063802647cc8f1916182464956af9f1e0e7c71156ad8d2a5aae34b86e2ad535aa47058f93073e3dcab54d6a91c020e8c7b756a987360ea470256a78caa3d9ab52c3831edd5a8e32a8f4ead431a6c34c811b06ce143c274569f8d360bb417186970b563d6c29892790b495a762d58fdcad373e5c7bb839f1c1d5a6627784ed1f055a5e0e392bead2b15c41c3569389de0e7498545e787ce13dc2f356918a32151ab47c5270aa1) (ReplayFast.packedGroup 6 0x125c07b4e7b85f23baa738c0d7002e276c1f6886b21e604249384e6f9cf639c4343867b06ce40ec73790309cf70d9c7389045206e19fc73790629ce3018c4db4e6f87da276a707c3011c1d39b62f88e5f861a0972728c22906724eb2720c6032705387e2ea946a9c37088c308944697db2fb48ba4e1785fa48c46f84e138d2a03ac24b922881e703cc8634e0f84520a7412e4e0b85f23eda702c229053a0cb41484901940a15e44804e0191ba0c7cb33486390c602bc41b4df9863e1f4a6d1c6df06b5364eb2584b89a2f04b40ac81be99e30ce49114c47885a25fa4f0c2f71dd5242e4e8948d121523ee2b8857311f527560c3817922c526ae16f81d889eb13d4b4b4029838e00a23c6c3392a7910cea05881e885b10b4268836706d210cc3c584d90f191dde05680b5115910b6216843306d20d9c8d6839f234d10b61b3836908661e2c26c84d10a9a1f6c3bb842c8f1b153434192e28f17472c1d183ad075247323a4c4ab090d1bc61cd83a120890df601b837c886713641b4836708661bc4b19878b20b51bc61b4836708661364378839b074e1e2c8274535939a15c4502443388660fe421684d909a20da41b3963320b6153497186830a6910ce378843313aa0dc44e3443388660d9c1b4963320b6134426c854d06d20db4254874888670da4378839b086641523a4c7db083910ce37883e70e9110b621989f3085a276a3c5d3e125c51dde1b4836d27691d2622389da8de3134426c836720860da482083a1208a15343ed904907f6111c1b4836d276a27ca277c4af09dd195e1d3904e8b9b12841919600879b081c27786df0db610a4428887305f20f3425e45c3a876276a2b4c52526791566114830928e514d61b483672546462c81a8681206d14c618195488a271f1425e4119822e046437b450d842a4a42279c12d03b913be1b4836d1cdd13b63d083c8898f110422489e084fb09f49c544718aba1584102437b899613542c142ef8122291a15ad1832049060e98f80f6822b0bfc2b9848f0d4902e62ae95570afd02de05b8bf70a8a367205bc5430a822f5a03dc03706f500061c18000807b5a8cb538fbc80071124b444001816e0bbc0008e0f00f63812000c2ef030602dc001803d00023dbc7cb835f09e6140c26393e724ea3a547d180350f1602e41c68fac8173144429385290a5a3e7c7d38eff0ab216ec08a86f0800301ec1778003007a0bb417182b501723cbc0008f04856b01ec797817f056a3c12177c2ef08e1131e05b8f4a88e3060c05b85ad1e4d0bbe177847107a20de47f7447185de345a20ac6571ebd0bbe2d38183816e060c7388f9a8307000c34d869902360da403d81831eee3f242848e410e9613a479780331e0a14442988fcd03da383c0bf804727b259da0c1c3d1030503a6993924b01d1060e01e82ed05c60bbc05c84151de6060c6fc44158302062c6fa42ef85de000c01e82ed05c6046c7bd8f7f1e4614243a58efb04021c7a177c36900061a6c24182ef08f211c408d8415098e5a742d585090b865a7c7f5927500c23f9a263c4ef00063cdc28985472d7e3d0a20ac4151ce23cca20ac7dd0e8a046c2d58fdd0a121d2c7868c471cd90ad601e80f185da0b8c05cd2790e3502de001803d016e02e420a851701e24fe415a864f098e4aec0f187dd25824dcc73d84ed1d4249cc9728e7e89db145c3a444c781e202dc01e93f91d22037470040f1882a145c05c80b70852000cb4c850d098e151c3ee92c109da03c4700450d882a02e405b81530a1a0f9c70d450d817213b6001803d17a5105605c80b7082a000c01e8f7709da3f441f38bd289db10547bb80b9016e000c01e93f91d360fa45e940b9816e105401e80b91c1e1734276841501723ddc70780b700063f441f38de71b221e2c960828d1faa5b2c7a944ed882a02e47bb80b700061a5432782b51fa253141f3865319e23d4c7ea824f0f1902e605b842907121a6423c869708fe02e432786570caa0ad470d8ff10306202c78842b58a1a382a05cc0b91c02062c79140b9882a1a6434a91db1ca2105405b91db000600f434c80b90a12387c15a8e1b1bf20f9c0c089af1bea3ce42d58e16856b062c06e8e86817302dc20a851723b60d8400180b91c36062c79d40b981721a541f38d911356364c15a85ad1bf10ad6277818b1bce3d0c2b4878b0cda1bc42dd8f3e8173384c0c58f32816f02dc7a782b5016e02e400186950d2e13b429a8f670cd636746d28da3091e127c25a87c30f8a481490686bf0d760aec2d386a48a6b1a5c34a93b109db02dc7b542b5882a3d4c05bc4ed016e0ad43bb8ff2856b13b405c82b50eee3fda1c7c6990d2e14dc1408644856b13b4339841500061a6434b8777056a1e3428b85350c8619141fc841705020e3c77d8e7f1d5200d402993228a6b13b43bb85371e2e13b400184150ce61ddc15a878d071f13b405b877700aa000c1c7879524b214d23c6cf771d3600d43c592c10f1a14dc9728f048f1b1a6434b86430c8a0fe414091fb1e090ad63398415000600f470f824f09960ad4140878d1c1e3c14b63817f1e5d1e367118f1703065b1a276c0b90712000c01e869908f21a5c23f8f731f7a13b47dd8e5f0f1a3a5c70f84cb0c864ba4322478d87121a6423f869708f2202c780878d0069397e3368fc489db199c2764bab97b62f4c2f08baa8173)) (q (ReplayFast.packedGroup 6 0x10a426f84d101e60cbc08684bd002e15fc926835c802f0da4010801706da0c1c22a844d0dc255741ad8673116903ce27380f31d521a549d940f38852139c25e87c5241a03cc4d389d101ea031c50d40f59c2621e2079c42909ce12f43e1836906d6383419294db063e226c7f4895c805b00b42168852805b139c2c584df09b21344075802d0b4a0f4c709857f27661b2c91480f501e6042c1b38441097a48e41ae436793da58a445440f381d600b41e986cb2452139c709858b09be4ecc268857f06ce1ba43678c4705f21ddc47d91ef01e647641f489ed093e0e1a3bbc02d07a6384c26f84d90b4a03ac365922901ea13442bf92388d97139c01683d31c26162c26f93b309a215fc16d82ed00021b2c3748fe30d9e076c47d46cf934257e450d46cba766042c027835d0976100624f84a1118d0d763e187c5240a483444094b91216286a027c00105da0b6c0ed402d821e013c273800f085a04244dd84490059013e273800f0d96384c376402d885a137c268836906ce425c8f191d520be465c83c804f00ce1e3c8f7802d1c2615fa016c36723aa00b41b491e3085a0d74010801709561b3c06691f522021c3c200879510624e6c456401d860e1b741ad400f801e007421684ef8212214a1e6c2770db6576200ec01d08990b9e4398857018f0be4718401d801e0cfc259836906da18b421380c7003a0f34425401d8212003e01080171226003c00e80cb1e0a12bc17384a10d2e3aec75943c785ea3eda173c893111a226c45682f5093a3edc3c287ab172a228a00ec01d1e59074e15394ca803b074c36d800f122638fc17388871182223444d88ad003a123c17e831b093a10dc22d42e783a60b9c226842d015e26c2173c4a112261b6c71f84af0042005c0e980cd0c5e0ce434b83c724121f0c17384ef1b26123c6e544ef9d6e3b2425c42e788521a1425c829509120b9c91441d38db618bc007891306d20db425584ef084e10a405193b31c7e1ddc25081d3078d1dde44388c1111a226c454801d2b910f1e25084bf01fe0c9c48d401d910e085444d400f9226003c1858110801f0f1c3bb869709be13642688021002e003c00e83390c5e0a84728929304520334277867704ba096c94293bb1a2e4e4a3bbc6db0042005c0658f05089a10b44de895f113e3bfc4d843c79226008400b89630542032c78283c71da23c021e3c0170042032c7828777002e00840658f051226137c268836721f20444a06857f20da44141e389c7938e228a4b1c021002e3bcc19c80cb12c63c161b4836d095618b42134f019136263c4ae89a11dff10dc77dc48f2ce13bce10380170042033472889638eee008400b80cd21e91dde3bb8963015e224a768d40d02213ace9598eb3063a25724f9c30113e5244e489810f106d244e36f92631da23bcc19189129de7128425786df0666081c34b8eb31d7748243e18ea91b253ace95987ef12c53aa624489db01d648a2750c48f05f25a1274dd5990efd3a5e36d8f2c9247123c25086ff09be134434e857f091e0be430086a51c62085447d935f124519be340866f0e293a561a081109d0b1e843e449c7863a4ecc4e38e6f886e02bcaff4e3d863a599a506c33f040d244e1938912940b0244b3f49ff86720a943178e852ab527ce155835a93b7123442b49cda56649b4b3949978be21b84601496b8a8a16da4a5c44300c60392496c4550859238e07287290f020d1a45ac0cb084d21aeb2380af2801170e2eb82f90f82490c41082c51c7914d62eb917c89cf21ac2738535140a0be474b453590d614d474b45878c064f7229ac86b1c261a5427384df09b2134427182f505ee252c7598109116a12bc5068535095227ca29ac4e7057621ac07592450fde25ac39c9221105a3fb449644e790d6043c43589970b86139c7098497062614d44a585f1281a5994506858701ee042445a89cd043a3b7c9c388e2939b0c7c1a4877d0952482474a458789be13442c1453590d6139c11a8313092e0084007809d01ed139e2738235140a161c26f84d10042003c27189db0bfe17842bf8535013a4312273ca050b86139c71889cc89cf276c4a588210e0a265c5028e0b12d608a4150881b0f4e21ac4ff894b132e2814705896b054221ac26f84d10afe14d427386e92381139e15080171ca2139c08492fc89cf1a5c07584e7002e0074255962693ff2814249830b0b0e137c268825d0afe14d42e590c729a61ba433b84ef13e5170e4cb89ff1d3628142e188210e0a39ba74dc86b1c2612a44f98eeb021222d274ad64713e539c62578e129cdf137c26c84d109c61f8c7db8347069624b44b58317043a086c4718eb302b24b524dbc6dd007d161e4358e71092e28144ed858713fe043c0848997116a0be43118901a436540a2c3ce7113b602444a58497139a39bc29d84df09a20d9c4db842d06e215fc29a854523b2238c3428e1909be13441b483671202161c8e783a5208d1a9ea81921b0d4d39be4358e6f1d2939c604589db0122252c18580f69cdf276c4e68455136e0dc44ed8091129639bc47182ad1ce20d9c8184e97821e265a738c9db1cde238c74a8e970122252c185808b06d20d9c22a89b7055a46a412e8681045239c48d54e978122252c1b4836708aa26dc33d82ad235139be7378e95885a26da748c497062603da737ce6f08a93a1e14e93a69cff) (q (ReplayFast.packedGroup 6 0xe8428b84f10a5e5b1c327969102aa1f7413292c1108501c67118f6b00e219cc1c78f1701d201447d6851700023bbc01583a52d8e132c2978fef02264f3c0a0411380023bbc34d86950f2a4a0c3eb81c10b4e16047f1407180a23eb471183a500023bbc0158ff701d2145c278853b06c2044c34a8697032a3c5c997930b0c9e399c038826503c24d049578fe30e8e1d343048605250613246d3856f0fad01c60288fad074a0004777802b0a2e13c434b81e304ea1844038814125864afa13ad2af0c1234ca038c1c10a76399c32783a500023bbc015851709e20d8408986950c22181c0a0879525061e44094856f046a01c47f141e38d2a1a5c6d3860b1a61078634c86950a0a17da0cac0511f5a3d0c00783a500023bbc278853b0d3206549858e670b5616b47f782751fc506561d280011dde0124015840e81d300047778061830e3d0a028c83700a23f1403080e91fb24d449a58ec31d46035c71140e980c20f447f7869b0d2a169c9c88fe280c301447e285191fee3dac7c780e91c4607847ec8061032a3b0a030c06100023bbc01b93c080c314540008eef09f600dc34a870b05324a0c3f0812900c2151c11a8ff30c9e16220f0c0011dde14ac9a886871d861e647a180451fc6071c39f40e99f1e03a47ec83ab1c4503a60288fc527d23daa028c5191fee11e417182e908fe10a40288f8f01d23b0c21083ff07323c5c14d826d03c234aa074c0511f1e03a40f0c3a91c4503a600780590a323fdc02880e91fb214ac34d869903c2214c27441e19f1e13fc7f9865307ce36442a58bd281d300047778f8f006e3dac34c86950a2a19541d380e903c63fcc75182532b9a0782028c0510a563f6443c851900a214e4295885100b23c5c2fd8e2290a33fdc7ec86551e2e10a423c82e305d211fc761842105360ffc1368d4501b221443444051885214647fb80011dde11e423f885d1fb213c44438fdb0fba1d1442b8ec3084201441cc8f1690af14647fb885d1fb2000477784f1110e3f6c3ef928300b2388c01587d70bf63c5c08e874b0a0e215a2fdc0011dde3fdc7ec84f11fb61f7c941802b025208d43ee87450a2a10a47b5804701ba4dec7518265263e00ec2fd926f0d12042c159488790ba3f6443cc3ad1c452176007869b0d321404b084853803e3dac46b89b31e8611244dc82a7055e032c4be94ef042a247a28cce2326663b0c7b5851901b63f12428d31f1d45210e29786990d2e208c32683f907220e843ed8fd8906f3d0c0008eef030a388a0f0cf8f1fc6000477782ed05b6393c0f081cb2c0d1dde16c92208c730ccca4244ef872a4e0a273c2e505ae09620e7c125039d0bbe1778a3c89c7138c5f5843717d1138e220843117dd10b6b0f842c89bf003c2848f3889a3002c98b44c7801e18e4723442d9ade10c46bb436b8aea298a1b4c60928f50b9e3018788802f0c7c17c8346801f0dac1738837002e134427184e7001e24b426383690dda17dc95b811112fe137c268857f002e4adc007848b085a22ec46088a30baa59e2216c31d2ce2248caff8973015e4ad44fb436985ce20dc1b48e7105cd0dae17384e7001e24b44d74369822212cc1b442e7906e139c173836b1312269c2458441093e12e43e1920910a20424709889b06561fbc254898e88030cec102436b89ce270c1b584e7080212ec3e1920905ce20dc1b581111c2612a4226842d113e591c4d8436b89de10b422684ad06d3005c1b4836b07ad13be17384b110a50b9e273877705ce24b427784e70eee0b9c4968777080224da3bbd3b3106e0da41b58989134e110424f8851097204243e1889b24120cac3f789a9131d0b9e27393b30eee042442e88790882127c25c87c5241a0b9a3bbc4e70802210c9d98887116a0be4b4a88a3063a0be43bb845b2bfe59c4463821d014625e4475863503a5231e18e82f928b2116c2d49680916b4ecc00b836913ce286c4608441063e57fc3e980a31c81221e20093b31b261f0c9048887116a2302443c2f92d2a271a421d3b3108604244638401124a221c22089272751231e08493b306360854b4389ed1436231c22082f90c01210e9d9885d10f2210c220831f0b2a51624d4c4a929b524de4de82f92d2a26a2429ce1310a5249e904836906d624dc19594db0fde12a44934c478966218a4edc7c3097909e6111827891f70cb447d49d1853a4a4a4ddc49f1bed26861949686803b0ccc00e4963a11656e48d0495f865e49024aed089123744fc0f9919e921702b42e648638dba4aaa41bc10f09ce20dc007890a8eef10a42168776906f0434273810f13b621e441b849f065612ec3e19209240a218c07f49138dc21c32431cab70c06028c00b83692706218a485c92d10a523ee14e93dc916b286c4fb88ad86561fba454c35922ed224e1839558911b0ccc36948818a8a08642db487380023b6c76983e71dd1215e7f181c71e851bfe37f86a486bb0bb41ae484ba47e5232418c49307b602448c2478fa21244440bf900e8eef11044d746e586023a1a35dc49f0d751b3e1928e0c87a7412c1e990588d97578ca5c4651863a577a26cd1c7237a19448e443d3873a41921b6d3850e7a00a2016c213246d005e00b84e7001e11540164367acc612f21aec00103b5055e195945881eb055c3cd40f3861a5222010c6e52d35005e26f84d907a61694016858b09ce) (ReplayFast.packedGroup 6 0x15740214483891612e223fc2f92876486c705447987b61274202441585d21a5416d800104b217fa207c5bd0cc219221ffc6492726190a007c00f2bf90fee007961487d3003c73243e5801e585a044c00f01110e460078e9c871f003c77c438b801e560a05ec00f01790de6007957686db003cac2435d801e514a171c00f0b410a660078e4684f3003c9a14275801e155a135c00f2731078e007934683c3003c74941db801e3a3a0d1c00f1d89067e0078f98832b003c7214189801e12120b3c00f1e71054e0078166824f003c31940a1801e53b2040c00f29c9014e00792e680a3003c96e4043801e028201ec00f09d1008e0078022806f12ac31686d0804309d40288043004200f421480370cd619dc17682e303fe000429d819f05d20a4c0c480531dee1a5434b8f671cb63c7c13581eb174a2e8c5d0848f0b565162029c00105d20b6c12d86950d2e2e9c5de8bbf17763c7c17e85ad091e127c37f402180a2008401e80530d36120c23c8697269e0f5a010c03d0042115203bc493230900860a9803d00a2014c093858b007a00dc00082e905b6014433b825b0852010c29d86950d2e476c0108bb117662eb424f848f097201dc70687c5170e48343e640218a76476c00082e905b619dc12d866b08f21a5434b847f038a3c7c0ca8021251e11340408426832b2f6c5ee8bd705fa127c2d6838682a70144021853b0002069a093c2ed05c60812029c2e90732104c171853925020a5493082ed05c649e201ec051007a014c02140f1a7460a540b640538a76476a01ec0f100a2065408e803d0e96142c0d1804303b6000417482db04b614ec029868d19ee071401d847f073211e497c842080a7014401e815326663ac406d8dfc807b0144029800f008613c40288195007a068c34c869b023a03c4093850b09d214dc0a98f671e960fec1c54127801e010c2788051032a00f40a980f1034604740a4853b00021a6c34c82db08f21a5c174847f04b6049c28384e90a2214dc2a3841d0d1a1f746cc8bd91b4a33dc96084a302c23d2c9b98d2f07f60c9413c412780a23d5c028804309e2065401e81a31e964c2c3ef9283024e38da0a9c0511e9d03c60288f4f0086014407880531e8e3d2c0a981871e3d054e0a98dfc807b1a6423c869708fe193c405803c81e3065402180510a7600040d380f08347010c02881a2832b010c028819503473d3c1d68dfc832b010c29d80510002068c0c482db0d2a0ba40f0825b03290786021853b00a200040d181890b961a5c5ee869517b60b6c5eb848f03c204549648b8d0ace0d720f0c49f24c9076e20a8f4e831300040c48ece832b2eac7af418982fa3bda02ec05d0ae615c460a405d9a0615d460f405380023b3a021c189006e1c7434a8699006e01440f081c90d3609d40ca80430a023c7c02986951ebe078c5d5405380a637f2021c6990d36065402184db0aa1010e00786990d360654aa184e90a5a4a7c0214053800206147674043ad1e1a5434c81e103921a6cb54857f05da0b8c100800105b6076c78f805d00a6010a0cac00f2c16065213ac6952d5600da0f1cf4f1e8e0ea46fe41e1801e000434d869905b60ba412d96250cea0784274852d033a15520f0c4db0aa5072633a9518838b00047678f5f04763a32030c00100c23b2c71981cb1e6506562a49364831301447a94155a59e0d12089d59f0efd03a6adf877e80f721ec441820b10f90186000807b00c23b8203dc1c7038a391203bc00105da0b6c0ec4061839238b2029c05d00c2071c029871f1e1101860008ec710e607b4652405d971a3114439805382f206146fa405186f200da021c0011dca071c7ee4037906e00dc0288fad00863dac0288fad00c23f6402981991e2e3d0c2928e4f267a39da029c0611fb24f5c7b540439f8a0e8c711403780c23f640288fad1ed61a5c01b83f900f6010c78b819900ee2f74b628bd88087003c7b580511f5a01847ec803700f61a6c34c869700863fbc2938f4300a613a402e89be80f719c43438ff707f63f1202ec3f90d321a5c32196c51371014e0008eef0a0213f47c7836d1fc5010e028805d1f5900de0308fd900a23eb47b58113006e3fbc28e80430f361d340298f1700aa4cac7a1405388f211fc94d8427083e19cc1c74043a3f60e4478b805325363b0a01bc00f022601847ec80511f5a3dac0008eef0d361a6423c869508fe149c07488d717b64c6c2748ff309d614047c780370f2a47ec78b929b084e010c1c74037806e4964941807b0bc204a2074c00101d23bba089c0611fb201447d68f6b00023bbc5ea80e983323c5c7118f4323f600ac038c79b0e2259da030c0511f5a000477784f100e23f141d080611fee0fec32a80e9071501860008eef00c2044c7f780511f5a01c47e28f6b02aa0e3c78b80511f5a044c7f780711f8a0e8402ec05d1ced05561d0851700023bbc278864f0a8e1f7496088051ced044e0288fad00e23f141d085171ed60004777869908f21a5c23f81131e2e14cc0aa880b0502199c3268e231fe60fe40c48141265a1f920aac00f0d321a6c0288fad00e23f140898f1725ba0e8429d8f6b08f21a5423f8ff7083a0fec32a8d9b1b321a242f985cb0a1633cc6c68f8f07ca0fa49218223106e34ac1538bd482270e840008eef09e205f402a81131fee3f6c996933a822701540008eef02fa)))) (q (q (ReplayFast.packedGroup 6 0xcc418b811d002a007c16882a901960d4c03d84a70cc62334472860b015a435c0f581ed2951198e08e811b0cc6182c05690cf02f2435a331c903041624ba1a9c11d06a6198c30588b7125e1b360a580ad21a5198e08e913f21ce052c056888286a721ec472860b015a439a1a8d17f21b609b489942d18206046c0e582d302420b420fcc10303960cb41698121023623cc0fc88d105520b4612c800d003e59f20fcc32d065e2444105811d02360d4c95841c3a24645f40e391be8207072c19881c3065e220c43e810311120cb444782d110f6007c00a80cb041e0cc4196888f066604741a7913309b6557c86d917d04da45fc331954c8387070c0fc42d1823a046c105814b024a441a0fcc1cb06660cbc49a8909041e0ccc1968975015a007c00a8331019607e20e1c10303960cbc0e188ed065a0cbc488890f0d22039c1988015003e032c05682d10e6653f2168c32d065e244411182fb062e1d8c37b8dff03f30d3c86d41c383960cb4366810f03960c5c41d81c31089040e0e5832f065a0ccc1988317020607e44828a17129e22f44b781c3126107e60fc81cb065e0cb419983170d1e0d4407384a105a2254c4848975126a0bf40d582230dee1ccc95942d186a20b440e58779065a0cbc4888331002a007c06580ad069e43d23bcc1f906a212843bc8df6906f162c4b181ef03da42123bcc35103960cb490986cd821e211a1a8c1cb066222242f088a485a30d4c0e541f983960cbc196833306620c5c47e8a091162259c49481c3128d040e2e581030dc2300c0e5832f065a0ccc1988317107621d44228833108e20fc0e1c22301ce1a44acf87331f9d040e0e5832d06660cc418b8103121223c4481887d11e623f430594312b4620a2081c5cb1086072c169810306a61aba081c84309ca072c199832d09b619142b38103021e21b2081c5cb065e0cb41998331062e0b4c41b81030d62300c24481c303f224e44a0860b087e1f4a0fcc5db10b1070e4a985db13d1040e1988333065a0cbc41b831709c2136c08e83510d9a070c4a98975118624d417d8223041e039c25081ab22fe44cc8bd8f1d05a207cc13687390205070e348849f038624e44478911041e37dc17d80e7035608dc41341c3893e046c305943110561d6c0fc8f61038507e608e890f0356083c48d81f88387182c17d877922fe070c8924837941222c44b38929128e0bec07384a703561de240bc4d309ca1a542fc88431fe5072e01081ca860b1124b3841cb902e21441aa960b0602072c464830511e1072eb05883710a6047408d81cb0f1d214e08e811b10a6071c3c74853823a046c8388ff902f641ba428c11f002a0484a0c48439086283c4a785db13c5210e42189410baa253240bc027102e48ea0c0d10d030244b240bc301102e0d5c428830586aa0c14429485d8f1e215e811817b2265214e08e811b0f1e049441d48518236047447882192561210e2eb85e113b9205e08e811b102e20de1828838902f0d540ce4805823e048418196352c5a0bc220ac31906362442148c2232ad108e61e8842283e310546f841e7812221120e2c44306e20f641f84155900a211400f800d100a025c14881c502aa21340f38f6b2475079e111811d002a007c08d831706620cbc19980cb106620fc43a80e7015a3f3c34890a121aa432c39982390dee079c86d4155838a007c0068805012e0a4408f801502423dac178815510ea0cfc19e80cb106620fc0568eaf042a5a320aac2f529f220cc18c82f50446047419d833f107e21d4348885901223a24854907b03e207ac0aa41c5803e003440280970522047c09081c505e220dc40b8874906f0ccc405481784462164ab4886f0dc2213443382f50882122cb45441590421c14b2d41c589a6139420a81c490170cfc0884291801a007c0758805012e202c422801f002a03b414880cb023a046c77a8ecd1d5a3a2c136823b1ec63d743308f6890170a44075884685230b84076811d002a007c0908290900b003400f81210236495a3f2c0eb0d2a0c4c91d47e18ae6253a3efc77d08ae4baa3eec6eb24b51f5e31f936885230a44ade82928f9b065494b479b825e06723cbcdc91fa51d360ac929280c30b6418081b503b20cbc03093c50a1239ac91d82e325e51a6e37890408bef17dc4549479222117dea8a911f0316403a030c32f06020d6c087810d0e9a0ba4000825b05da1a6434a85f703b20ba4000825b0d361a54a5580610d3620ec52f8a1f14c60d7424584412ce2295a3a6c2e90002096c34a86970be61b8a217c42f27011d2e3cb80fe8e8f1a3c249875e8e3f119c1f8471d89224f4a388c20d102d1c2e2d192f28dff10dc25c468980861b5232ac49d09050fce2ed83f287bf0f7c05f84208033006400983fa8c9b18ec31b803c8c930be4a334519a9a614643f746438c5a17a4285855689bf06d426f4633836a181693384df83fe48e426f81d88bff06d4a3f45fb891a38022d0c31f093e59aa2b7c3710791155e25586d08aa7125ca478c03090a3f2a2a3c31d0a73500407f45378bae525a28ec0af263914663d387348a1716742cb803c83af00ac0bd80471bd24dea0eac1d503ae0bc20a0c5290b8a00f2038c52500e20502278c6b108d611cc36a923b031113a60bf932a82a71354150822909ae132c0a944858622563caea925b0af600f2021c52f24b6) (q (ReplayFast.packedGroup 6 0xf7a475c3032a2d0066005801891af0cb44e848c785423942461c4fb1895230627f930283470b7c0d1423785f608da45ec3211cad22ee19095d0916f0b14a9942678d22099a45ac0ef27e91fee18795c286bb0cd41ae41d1863607421c0c7fb070122c617d959c914b0bd4a8f48a385ea53ca1bcc33906f1227e27e959a91370034a8342478002091a44bc2ff1e51067e150819e911f00c470846fb89fa1bea2ecc32d0bb122261918fd685db0a9490141e38672078a0d1c2ed0345221e255864d0da9220e2558689860e0ccc36e868910c521f619986df040d21d6b3384b890cf0474aeb484d90ce047c08d935b109921ce41b909b03d645ba426c86710e658d4188830f062a2132439c867023e046c439887505a6076243ac567004e047c090887510f31a54ac648758236047c436831490e7219c08f811b03b20c3c426486f867a0bc2436c30f03b1219e03d88f5002a087446445378a6e540a42fc8f703de52e242cc11f023607621c6c4db09a60e3242ac11d0236214e3c78179030a4062402c80500f51f4610a87d090a3088cadb48478542096a422c32f1009210e08e914121d246944b1826d122120fe12982b290671f3c38291fc8fa3129c3e88df6902f16547a447e5a72e52e23f0c3151279177e2ef85d309911de62478e6e8e9b0a7c3a646a786824eaa29bc77d240a0f321c8c2f92a050c5643782f910ce0c5410a883f29de20cc250969510a90c5643782f906961dfc9068e3110a9093617c89010f8107c69298434820719d433c955e803707c41629568802b047408d960b020614dc08184d309ca17f418a81092c1601ec14f8015133225644c98897130211240568323091a57fa00ad60b02060c5414f81090b96003400a801f00360934af88391116223f450086a713910e461c883470efa1dfc904920d2bde22f44b785c389424aca126d60b020609341298e7f062b0c5443681032c16047408d85378cfa068223fc44929c510be21d86110cb50cc60768330882b02b42174315862a21421e6d4af29710c5603d884d00f6582c081831529de211c14f88670fc2105218ac0ed0c9e0994159824d06622164222831910ce21d4245860b0fa5040e08183150212219a18ac10302120c541e6830d0242046cafb8260879b0f34b05807b05661de43f0831508fe040c19b87e529de105620a85c3102614da2e1c48b10b114de21a885e882b1f3c3828347063620fa18ac1030212040c07683cd2c1601ec20a82b3062a0cdc198923b0dce205a20ac10329de11fc3bc960b053e1054422447f82060f34084886c87230c7418c888e83e742d48d1823b2235040e03d83cd0206582c3bc88b710fa044445881f325ee112417b88a5072222f43f283172cc10e46006811f002a006cae08317058a0e44ab4888883e722dc2248c03117a123cb4488c303e60a7c447847f114907ce45b811d0566222419c92b50a6e180caeb41038ef20f34b05807b0206240c17b831d13f6044425081f3141e123ca81874b0efe02b4906896d1f5e0a7c42141f385ee0c74073811d0fca0c4c24b86b50ace540c3a5877d0efe02b4904920512da040414f8339066a2534509892f0d2252e410681ab03e608dc89e41038ef20c7442881030b851b2625084490ca7123c25c45c3801a007c04e83cd0ef23a4442185c30ca657044a089d7091e583cb2d4653929e02444f145c3908642cc2e195c1043624122e1c94113ae278c24785c2820721443bc831d2c16005400f812102360a7c18580cb04c2022c0818653015a1b244eb89e308923bea364c31d2b82111450084a10a8d194e4b095c112dd040e60187e5020623cc4b3896105ee12842248e3d0905040e03d80ad10a61b2419e81030696439487387810ca64ff2429c5b9141227a4224848b2ce1214603d8110908b2164ae0886e907710ec4354779879a582c03d883b1326225c2508999089204443bc899d091e59c425c89590f8a0a7c90687c112791de64cc8449023a003400f87e5062e26142459671057e256414f8339066a24f404e89a3122e176c048945903e642aa1e6d60b00f60a9c1e68779112e20ee084884c8ef325644c984a1256648243e184a106a626121e6d60b055a1f8415383cd0ef220ec44784a12a061e143d5835312c120eeb0582ad0fc20a9c3bc807b0222007c00683191f6e1df43bf9209240a4834412888910fa088c41d8883041a06ac04e88a501223a0241dc11d1076230c24f8fe090770cf43f2811511791f8617a82f711e11de64a389671cfa22c417a965b04463bac05694f90efa27bc3a58a090c5a118c852936912510f36084883b0ef2582c1e68109054e1f8443343cd802a007c1e647e185ee53bcb2783470efa481441f89bb10e91de600f960b001a0ab4084809701da01ec27084d302360c5419885810dd253bc08191a3216a446c8ce823b0fc11b3634881ab0b2a099a331c0ad01c10d4e220848286a3196ca2a834a86631a5c19f923a83cf079c42c42d1868e515432e41f98942072e17f969482ab086c8ce4103820623b410d89168207083c10a88f480f7072c196810300f60b4c15581f9021e055203dc1f90206072c197832d06660cc426d8015003e1394322807b1212230c49a82d1019604741a882a90d9a23a2168c20b11d20aa4b05407b89ca072c199832d09b619140fc8103065e) (ReplayFast.packedGroup 6 0x5ee27284d3030a19d4341868101ea1524296864f0a16408c8ba917d02f60a343c7879524b2379c1c191708a1701540bf8179206a40ec3c7933b0b76136c3ca82350fea0e0c2f3914289cb061434180f50a5213868bf817f2079061634185290a5a453426986750d061a0407a852d2266451c8a59019030a0a348848795070649646f3914289b700e4a9244d38a5614b407a8683206645cc0bf9144890b1e143d5849f091e12ea1c3c33d248103d62a485290a4e2f5c07a8bc1070e2f747268aef09a62f7c250831d17b60be4a328b8d28ee2e6c10a92ac870f15245eb80f51782136c24f8bdb2cb259b207ac0f50a922f5c294852d0a4e0ff45ee849f17a6122c25d87c3241248144dd8b9b070e2bbc67c94fd014609b491e8484870f15240858a4281eb1524294852701ea2f041c38bdd07fb1b7c44643878a9203d45e08bd70a5a149c24f83870dc259641fe8b9b2bca26ea1fecbdb093e257cb418b8c870f15245eb849f0d6e03d45e0852d0a4e1354265916f1bd6257c5c6968317b60e1c33d909522cd0e1e2c1967481eb15245eb852d0a4e0ff4214868101ea0e1c5ee40f58a9214a42938e4d0aae1b4c94b8aef17aa0c5c07a8bdf2c050ff62a48bd70a5214b4293852b09c22f747268aef17be128438384bf0146108c5ea83fd1c6a1a0c14b80f489c315242968527070f0e1c26d8bda870f0c7c5eb849f0d6e0d0434e848f05f21ba48b792ad0b520e1a26dc4db0a92134c29685270a76139433a84e10ace243c52144e589c2159ca478a4289b715242698bdd17ae127c26d44e18b5e080c6f544db8fe21eac5ca8bd089a7152429485270db6155c36886d308d60b4c358867b0cfa46e4b1e95fb17ad03d62a485290a4e2edc2428d19043a03d46998e4d1676188436d8d311d4234b207ac549176e121468c821d0a761adc07a86751a5a1ba424f8d29172a1f2454a87031fea243a263c571124903d62428d190a922edc10e853b098e34c407a8c031529131e17c8d290ae2483c71840f58a5214b4293852b0a2219ec33e80f4890b15245db85270a5a12144af8c87042614a429d84c7111a34cc2ca91a0898f1b7c6968d331376165441587030b6912162a48bb70a76309410c84851a6215cc696920f0229121661284d509961b842c18d292cea15d433e91c081eb46c48e1914f2372472402a859501ea4cea1f2c55d2a1905460f5804d02a10e3e282855f004500360068688871b0034441438b801a221a1bcc00d12110db600687cc86bb00342854331801a1932021c00d00850c56006848485c700342a94299801a190a0a9c00d02a509e600684c6801f00340074275801a0f92044c00d011109ae006838e847700341c540bd801a02f20f9c00d06f1079e006836c83c700341ae419f801a0b8a0cac00d053106260068278824f003413a4121801a09aa08fc00d03c50476006819e823700340ca4105801a0622050c00d024d020600680a0807b00340404023801a00f200fc00d0045005619e833902dd00360828015001a05dc1c6800d023a046c00f9356820b21540064103830a408203dc17f2029005600a801f801a08644264015801a047408d92b0801b24c40818839100a01ec00a84e109b6047c2728121022203b4a7781e7001a0c4443c8331066e04142d28645108500360f388390206201403d8015001a007c42c8309012e42d408d911b09a613942fc823b0fc1079e41c811102061bb4076807b002a047c09094d710f1040e40281e7020646020f3c07b023e005491788391262046c0ec83110fc2003400f8097023a07cc0d0410380f6047c00a922f107224c408d81d906221f84006801f012e201408181e7062a42cc4ce85e1130907ce402811b0d0619f40f9423b8476468a41cc07b002a047c08d886c900b01ec00a81c110991b5e3168e4c80f701ec084883880f7239c34a86d711a601ec4028845062e0ccc46688d911d2238424696868daf21ec08e88c90dae23a4468884d041a14dc46648d190f61b5c47484a711920c7408e83490efa48141e686c10b2a233236bc8e7119221ec18e811d126a0d243be920911ca1b6c36b88e12282234425f826d1c6a469431688da91cb24d443d88e117be128447288c9063a24ba464c11f02360bdc464886d107124d610d884c8daf0ce436b48e791ce21ec49888d3063a2384b2c893528ca232249ac1c1109a19242b39635061e20e2498c11f02364d6c03d492f8892116a496d2b3241647f2494c48d0b99219e38295de8daf4ad4317920110cd0b86170847b0dad249e18c946487fb459c86c83fd22c1249624a8648924702b43ef491f81464fb242bc48f0c91215608e811b0f1e215442b491b85f253e20adc15b04050a2ea2d94c30da101f6145828505e1012e03e804b0ddd001602580670009245e11794be9013123c2eb88090f8124462eb94271161243e18996368e1f1c3c99b80348fbf0c74aef87df28c918ce51a8df114590b6e19a869905b618ca484c0bd123924161888695066a06d416c92950c65240e255862d0db60cf436a4901a16e035c81a4479867251121aec2a106b9074610681d0885710ac23c41d58002075220ac323082923f617a8eea86d3127c1b448f581da3f92479c6df13fd1bc61d186f091e30b74a934897841e225a476c0011bf513a602384e8828304840a043df895a))) (q (ReplayFast.packedGroup 6 0x60e0068447088226b2021c6c50085042e27f84fd121d021625784970d2a03ac36d8c03291e18842f485ef071e0a6424383e1010a3a42006c00d021e003408581830d220b0416189828583042c0c1849f0cfe0b02161c48d06c1060e085800d021222cc087899513b2060c50186950656129c07582c32a060d2cb2d82f7129223fc748808b0a8e02b44b49221042a24aa161c1091166129c073869106ca0d8c3be875f0ee5060e25380e706ca0d8c1c887470efd042e006810b03060b0c1678a0313e2282c3d8875f06bd0fbe17a85db07ea0d1a1afc497071a26541f7835e87ab18fc1ea8fa886bf27641af8365087f0fc4202c08b1d210fbe3d687050ca20d2c47f821509d90b3e0068183058610141678a11142a125c1c6899b13be042445c84a109160b02167c67f001a060c16182cf021e267c16084a10ca90b3e006810f080a003421f89a5059e24fc0848899094212e43e287a506be1dd44c343d587aa109a167c4ab062603ac084889909420fbcb3884b9059e0b2c4ad87c32bfe18fc19c939304523ea43ab80a305360a542c5814903fa0a7c48c944f11a910fe006843f05821284084965f0696085410d888528ea21fa21fc2c109421fc2202c10b001a060c16189f913ea10144c6810911561284160848b13a510160068403892e19f2161c2c30ca6042408788b911321b4445343498dda1b52161c10f080627620c1c00d0216060c1a482c3080a10fc4f8887d132910fe347848f087e26341f787a2887f21f4247868f06c30d941b1810906c22262202c9f510fa267a161c43f13ea18b4501865509424da44f289330916085420282c30c0110fe21f874b139513b6a3a892a887f1d2c329810911410d26085800d03060d2450c43ef86ca0d8c1b0c0e709424e921a4ca0b0ca61fc20c1c18306921b6c4e743498306273c0c189c50593300c164948e8307060c36d8a0b13d612341af836506c60d241e48567121e172c1f7937f09790d263cf851283070c4c24b948f1806159c2e581830ebe0d247c082c9115627c4250868886931d7c1af836506c627ac1f784ed0f510b262828298801b21a43d98869001a127c348836506c60d24164810d109d0d26434800d093e0b02164c2c910690036085886110d20d941b0836310ee12ac21f883501ce12841a4884f0666003439d88710dba1b549d28fab08263f0a39dc877021621842558349109e0034434843f106a128439d400d90d21224247800d10e1194e2508652869321dc43484bd0f9e1c1421f883510d2194441e831d094251d4420821506920b0c20287b38916216a21fc10d109e042c4308869102612f442487cf06321c14aef843f06951e563e384bc8ebf19fc4ec8491139519fe245867e8e771a3c202465381ce0d8c1b2868f091e1d7c3e28652880b0d941b182c981ce4e92085c10b080a216a160c36506c612e416487c305860b043b94405821210120f8c48f03e21f02344c35f06ca0d8c7c68f89274910160858405015e229a164c36506c621d416482cb2749195608488be880b1954085885b080a0424453443f842a1e52202c36106ca127420287b70e76039c07f82cb087e19fe24689c08cfb12bc00646558216276201dce9100764c7c9468507121d113633f86850d61042e085867d11660424434410b8216195424584a307f2113470384b906be0d941b087c30f8a1ebc3d2840501ae0fc2269c2a109a5195624584a30d220d941b193a4821719f41b28361021621a443b8835093a19543e187af080a120e051827682171ecc0858805118a282c24e849306ca0d843f684830caa255430187c30f8a1ebc3d284050d12028c05a8a1512ee0cdc15093dc900b124c1b28361021222cc24e87ed0caa222c3e187c50f5e1e942028689014602d445c88c71121120e1b2836123fe495432a4403932a1b444fe410b86be0d941b08a03143222fc24e848b09061f0c3e287af0f4a101420183f1014602d4301809112e21c544a8810b118e1bb23fac14b01a91ece3d987b08fe3042446247b3893a122c189849706be0d9424187c50f4a53541f847b1821222ca3bac0910fe119f61b2836301ce1ec425280af0cfa1edc3d9873b01fe0b2c3ba848b10d2043c4ca47a3821622aa344c35f06ca1a2221fc36506c210fa1fac7a307e91fc62ed83f48fdb0d7c1b28df10bc24b4a3f0c5670f9b172c487474b86be0d8c3a547b1894a19f495396468f2b2104a3a883c8e970be424a874a8f1f02d4452477b857a50223a5c5710ef638c221fc43f0f621012383c31d0e951b461af83650baa124c96986228d13175424983ee8cfb0d941b080af080919ee18092e087eb0fd422c83f68c9b0c342f880d28c8b0384a0e865a83af09b40eb4643ab6a02720c0c9d5030118ce2e5865e8bcf1124b1d4553843a0d2a288c1590a6d142e28591d7073e479a285c3ab074a4742272c63314451386904920510bd134e1148e5e887f0d8c1b2875e80ef11046f88077103e117c3d5835287d716d43f694b8851b55e46878dcf0bc2377a0c2c335054653220bdc49f09422dba07acb81087e2dba01ac17b0cea1a0c34080f50a5a149c01a9133043a08641099147229642a41f58d57194a257c62240358d0603d429484e109a601540bd86750d061a0407a852d25ea05fc0bc903526761e5492c878f2076400c01a83832285) (q (ReplayFast.packedGroup 6 0x1f2438189d5a7422d224e9c20f0b652746549847f155d273e2f38c5293971eac25e84411b6127262b88c6e938f21343c245f3a64217cc01149c5898a564caf049c384d63a424e0c25f0a9d16fe25485be937f49fc4d849bd9aae357403b8ce0937319b43428422936b19b43428420936712a493089b328ad09468c0914f02fe40fa123c24704a21aba4d9d26102e91f9e25581a510fa1f9a4cec635133926c6085854c83af148c0eb4963831605fc8b4487390e6258a404cae510122a42293c55d0a4e16924d7c50504c126b602783031ca60d6a4d4c449088236b24d3c1b91dc513b619984ec84670a04a75400b801604bc1194243934e2cd45b680910bb6090a4d3c7c12592175459647498c7e235a35dc6970e91170e246848b1b590b0e301858b0d7502fe57485c3172d02069ce80bf05860efc04049a589fa5482116c22d1141268e2558fa8933f5304527499d8c7e1b8a4cdc99b14f51f9e93f87e68f3700243cd9318847312a47d4863f0471266e53e87c114d51e6e3cd82c292b349844ac479b9dba1e6a4ccc1df12fa15fa48bc0c1122d2566b6187e7834a25640ce46c3826206820c0c4ab0fce4984361417d8302445c89b817d2321265628289888c87190c87a4993836a0c0ca28924c931f132c9cf498d865e06d4181924d12fa11c42bf40ef81de49424c4d42503b9261e09689859d8248ba4c1d26128b605b4a618fc6906f20dc7064981a32e417c0bf916687cb25f40ef83e50afd25fe57d89a115d125f60ef850903b1171e25485c700420bc24bcc16501924d724bbc48f091a32ca2e3c5c7083a10841cb92708f670bf45584299840e0b7401b862d2baa0a643d94975889236124b9d2b70e2a18dc1ae4971ac1a2acc4d08a6e92df347468d83711a3125b62f894351cd90fa6255857b0afa078419892a085d70b7c17581b907d2014496c49698956109c9c1846d07ba06242ce88a12c7d259e450870c92c30c7c18c8b4692bf2b446fb8a7492b712ac36d93f28bfb0c4423683dd0d6217f492d49598a0615324aac6db1419254e5938b4d00ee2d524a8c3dd1141253e0779406929b0bd43f8486f8d2e06d443744c5894213121eac4ab07a913362bd84cd121d252624b830f0312167448788a100860d824a3c4ab27060f5c31b863b077a228413a4941964e2d543e08b528c4f0324060801e8c472c645908623163d135e6e08d0100ee36b218ac4970c62189c18a42338466135c0b9493f88da4f1a49ec2290535208e22a94eb083e208c23a466784c2199c12c43e9845219041f443819bda0e0249cc6770d0a097249bc397011124d6330866d04b924ce000922681030314040805300d124c66778d852982361a313c6270cc224c2285c4470882365203bc09100ed0f4e28583d292632284487492f854e0672495c3dd0b912496187926a923311d4a2b45fd8afa17f2472c48b11c924266b48d611be2338a47fd65b166523a63758c0291cf122c2468b5c91cb12346d848bb8c1622ea470c22311b7052c13748d9a8b6530c31c48d583b2077427e94228207040c88748d38c06559c10148d1825a48bc0ee86a91d81233600980070139232622791b88c87035c85e408381d606d4321808310f123166e494111bad12de90482f527fd10f6301835087df111404883ee820b575408243cb891a10f41b884b71d0a0f2a45fc3531b5122e6245848d1b5118ae36d95d5062a563c0ca862b2cb922ce24b88ab8db61eca1f9c44507e5229e04880e0914b176c0488e02914315f42bd802291333724aed48918b9606247ac865a91170a9c2f88e24910f12344d048858bb60244adb48598b1e15ac2d945c5a4820a1c2e2949e8f77133c9b5461b863e21622dac11514c1145630d85930a2a16d237cc6f90f75220e045938e83a315d40e8487f892656ba43dc31f0632352234cc699252921de18f831d16ed21c62dd87bf8c3e1efc3dc4845863a2112025c11b0e290036006804a800b003400245df801a177a2e7c00d0b9d1bf600686fc8ddf003437747bb801a1eea3c8c00d0f21132600684c88f7300343dc46f9801a1be2379c00d0de5186e006861a90d306dc05e4867863a0c6c58d4861a5662a6a42dc2ff1c95117617c831b06861dfc34794650ae606ac60b845d046d216618d8cc090ab386473a829f1db90346787922101a10ffe73583fe9087210c56a484f85fa5a52426c7ab1093110425e484586322cfa421c7c11511210691c81d909be08c40ea483d85461e3241cc4411b9920d62a185b6905f23ecb2288d6900b1ccc39a86f70ed656b23a5d5a52565049e36d95d5024d189618685670d521d2a093c6d50c4a049a1f9c09107e51cb618f82150e591216242850c8fe3085418d92ac8fdb0aac03047b7842a0d2a3d9c62106291ec63be834684d30cac34880e72412481413487708f53014ca3f47a38be21b84966475f84520a7c7a6474b84c2048ca88473b890a3d02368c2df1e891a263998827156e53f430180a311f519fe17c82151005195605193dc8ca70ce431f81828c030d8401145138c7e23ea276c59707150a6614c90b106b90fd6118821e87c306ec05e4365863e37dc433882e86c7150c092818e86c30f7475e435f8ae20d2610a8648830712bc1a4400d830627640c1800d088626d2167c30f01ed0b0e2568081020d0b06294810b0a9d) (ReplayFast.packedGroup 6 0x3fc05188c72ca624241ec80a5137a00bc4e98c3e87b3194c0519653118e128425d87c50f4a1e7c2558fa90b1602944de83d9005f12ec3e487030f8a48343d2879f0ae2213c96485af127633942e885dd0a7a0dc41e583c908ce0ee41f884c9005e1bf21ecc653118e0ce431f92b5095633b46b9809106e22ac41f8830f08ce0f641e489b50ace590c14a42eb89563ea42c586530d2e2d2c5aa8803144e2c0c075830f12a608a4150932127263cc4175400d8d7657b428a83270942271425d80730f86482407f867f001a216625095ed09761f0c904867f0f8a483495987139a4a5234611467fa566346a006c1c12bda128425d87c50f4a1e7c3e19209256634944ab85711a3a110468c896f07960f2423383f1005e0034389806e8a2b060c35d8b5516961454581948d103e1eac4e384bc8a2b060c35d8b55169615c4af6851508c22d3422084bd0f8a1e7c1e48371169114560c186bb2bda2d2c36b862d0c9e2d542b884bb109e1f143e48b27241a1c0c99092c9169a174422085dd0a2a162c1ae83670b5e04e433f853b055a069a28ac89509561adc1fc86d905be229442c8515245e260c4ae48a5a45e19fa36bcb550ae22d4cb3987c5241a4b242ea8b4c8d7712ac0c186d7192e2c5424684a109761f0c3e492090e064acc642895b1f52327c2c586bb180215d42d7854119291aee250848d09761f0c90492b3190a256c64f844909563ea43e387290f8a1e941888c9914de03ac24b894901ee1aec63946d783061b5c452832709563ea431f895b2c62552c4b895fe914b12ac7d4858b12b62d2c5a984492ce61f143e487c70f4a1c0c39489d316062d3451380eb092e25247488b270d77022c45280e107b2028c1ea86ba8daf060c36b8947094224a42c589cb2c6212ea4e5c7c30f92482438192b31846274c68d49299362272c6918d67015a24a24e5c4a12ce61f0c3e492090e064acc6118d1b0aea083c9d08d18928f2d2c5818575041e251c2c58367138f11045a64947928e2d4c4d8c6db006d251e107857513ae59ca36bc18305321b5c22b848d1696346c4e68d668daf1b5c19384a109761f0c90480ff01460a6418889470222125c0218968928f1b5c19384a109761f0c90480ff01461f1c38082992566348c22481110f520acc4a384ef1a3226c42a084552365251e14c954b0f291ea67488497128e025404983970f52022236bc29916a61124b3987c70e521c0436b8a270f2a3a4404580e112e3028c4b4c3d129d51ece362933f06611b5e3e387010e522ce414c8b5308921b5c1598a271d22022c07080a30f2a4e0c93084552c391e56301863b0c6e196c45087cc8daf1f1c380872905322d4c22484ab02221b5c36c8e9105be022c04a809328fe038400f80a3072e25a214cc6db05311b5e301865d0a822d2233fc21315d9060e3d981830f2a042453e881314e60be474d89fa83071ecc3ca81830cfe282440986d7093e12ec3e78705021227f236bc31b042a143442b87850ae2272a33fc1830f2a28243d98813042a26846a991fd0f0a1eac6ea84bc83071e543d9831b10263b744b882f913fe060c36b858b0a1a19fc3cdc7850f5612f42238d88830709dc19f8183082e1bb495b879b0b16110433f8dac92e3042440989fd138e2b3a3d9ca0f0f661e5408489708f6727743ca81090dae162c55387b32ca612f43e4870313a629623d9c6d710263b74084858b1562594c25e85710f8a1f2490687031c6216cc2d787b3042614ec5418e75148127763ca881313ba0424af689d093bb204c3ca833f04ee3b740c184170dda552c3cdc9dd212d1e56505879b0f2a284c08488132c9e285c24f8a73091a27bc52984bb05ee599a4f7c813021229b45ca87cf0e0a27bc8fe85f1043a28ec50cc2ad130d285e0848a7e9427282c3cd8109102629fc53d844914e658645364a0b8f2a1e6c40981091416586c4d04a0b954608548fe884d8f0a1eacb1084bc8f371e6c08489550f2a27d44aa8109102609dc0518a7b2ce611243e387cf0e521c1407089ef0116282a3cdc79512aa04243cd831b14260bdc38889ff0f0a21345664a1393ee29923cdc81304ee042419f89550102284c0458a0b05661e6c17789f90f0a1eacafa84bc9427284c50ac44108922b32509c0a3097a4ff43e347958f2a283a4f3c6950dd6523c60185050b0613742b093788f2b04243ca8aa7091a279a508c9a119dd1e563ca8a0f821229ba506c7c30f921d9c3818a930642296454189d31eda485a3cac9550212552c25e8aa702121e544aa87c90e062abc0848a5911c32a942ba820f27411e5619f8955095a042413b88130102028c731879505661e6caa584bd141a1f0c3b38a9314820c844704a0d999e2ea41098ed48f2b09dc051895514162834aa587290f29282e19f8081026e282a506c08b2a960382505c31103b20774172857d04c21aa44b94a0982125832501c2f71f6d15e6106857910ad280617c89ff889259824fec2150a1a47f455049fb94fa382c53649f984220d2a4fbc2150bcd27d653d8a5313e3086c2f349ef94da0f1c53549ed842a47f24f5d64d156127a62a093cc93cf268455949d193a22aca4f2c9a11b09278e18685f50d5d277e09a826093bb1c5413b841722ce07ac8cb49d38aea274a1dac54106e20ed2388c2f70e2127669e883f090070bfc107880293af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a4aef825b181e04b42a98ba484af064465582570b9a0a641fd831d0942064400684bb2bf21f1c3e787010e0a596c2778c7f0bce112447485cb0b56197a277c5cd07f60a6418e84a109761f0c90480ff0146095c62186032bf2162c00686eb180617b42fa948f270613bc1cb80230ac23a44a3f826a84af1734189829907f60c740c8800d199632d422489ff091a12f4b3882f705ea1f1c6498c0f19061ca438082568b9b060c08843fb853206440068183162e2c8c246831f093e310c25d87c70f9e1ca438087052cb62c445108497163211041fd93210be2599407995df15fa2284748839501160d2c070821d01463b7c57489b90f790fee58c8441061a2c8c18f8b1f13fe182c17b8b1315fa095e11488e91d22172c045825304ae26ac3224299832200340c183f91946536464b8915162a0cac2468e0d0f2612ec28d87c30f8a482490692b3190a0a6465085d30c9e29bc1fd8c7305fa1a94351856d0b990fee64b81cb18020cac24684bb0f86482407f80a30f8a48343c986031c1a162c150822927ba489416f857125924e0ca3f85cb072e0fea2e9cca1193e32642ea857125910a660c88183162a0034651832b29b2325c24684bb0f86482407f92b3190a1f1c38087c90f3a1f143d2879f053114561b887748533028c651832b091a1e4c3018e0d0b164e0c1c48c95088e0a641d88c7319320dc404883af07e2169c9e84299888e327c37585410cbe172c6018a6e8323003414c81910a2a5174472848b091a115c24485d30e5a0bd467d45d3acca159c38c45159342174c0c8800d030614522eecae514a229a45518a911f5e04b4156822906124c9228ac5dd06362e0c28a8b668d774c8427788a08ba706440c1800d0532174c2eec4a10bb91aae5288a6911162a8a2e9c9a10636174c59b965b0f0a1eac4248b6e8ba708545b78441097a1f3c382871113f247f4587897f11162d1a0c8d631032117362bb85d30f7d138616f922e832326840c843b1a70613bc34a9321061a17c4150822926ba4f74a82825b0e36301c16f929d026a1a2c34680230aca1aac205419183060034a6c84bb0f921c0c3ce874f0f8a1e943cf87c324120a645ab8d6b064e4acc07f8d27014606446c3863509761f1490686e90ae25a5442792c905e628442e582a104521a2c9ae929d04b5064631a80a31abe111c6b58191188215d44e9858b270635d41c4837586e20ec41e480d70e3d06466af84471aea0dc40c88cef156602441fb83f10b96119ca1e890e83230c4415085f1111608a49ae825b179e052409182130a8a018c0c84299801a060c14c837511ca239c2e185e7089213844ed437593420dd21bbc4e70b96022c3224375801a0a643758215235e4b6a164cb8114022e0a14cd631134200340c194d91ad60a646c381cb188212ec4ba87c5241a24c437382c885c70ddc1ba86f885332684006818329b212ec3e3870113ca357c2a0844905322aca164cd751abe0e0496f42998c6623a2006c00d0532128418e82c905c625dc25d87c30f9e482438280ff01462094b2d85cd072232444638c808b9b0e443298c9085c70b2414c800d0d760b8ca2e831d094212ec3e187cf24121c1407f88252cb6028c2868d3d118e340a171c2c928ba003414c84a109761f0c90482c9104a12ec3e787050dda4ad410a850d0bce3542164c29905c60b243d48cb112b632240568cab0b991ea617182c9001a0a6418e84a1089227fc25e82f705ea1f0c6028c7714e6482407f80a305890b261718299094200343d4895b0db6085449682c9152d1ea61718299001a1ea410a85e7139e0bdc2e196848f53003414c82e30f52128425582150bce2b0c69d8fa91292170c4a68d008f53128410a892c85c7003414c831d0942123425d87c30f9e482438288252cb61aec171895b18e2503453642e38d760a64250848d09761f0c904800d104a0c7407f80a30f9e1c1417187950c7e0ce418e965b0ca22ff41a593dd043a0a7c5c24795abbe2ffa171c6bb001a0a6418e84a1091a12ec3e787052cb61f0c904882501fe028c25582e318e20b1453646bb801a0a64250848d0bbb14f425d42e39f5218fc4b442c592921ea214cc00d03060a6458b82e316ca0b1428642e3842a179c5b1895b167a47f4162c7850f5621245ae4299801a060c14c82c516420be4718881f0f5612f42208b18858b0b8c1628b1e85c7256c5898b19088212f451087cf281a1c141e38b10858b12ac2f3967304361f1457e876305c60b1418c8b131f522c644428a2112922c42175c0a3243a03da171c5e704362bf4b3987cf0e0a1f1c380821d15d21124255965b16220bac5104299801a060c14c82e28af30c6c2bc42e3842a0c6c1719639097a11045b645d1863608542f382e316fd145610a82e38ae2215a14cc00d03060a6425582e312b63ea42c582150bce2c2c3888eb513a50b8e28a86db136218842cb82e30221145610a8514853300340c1829912b62dac25e853d8f9e1c143db4299842a0a62175c12d05d50a6614c8515805e1e141ecc7ab16d612f2175c9490f2a3e54436402f8bce47f45a1400d83061aecaf6800d192e2c5425084bb0f8648249598c85256a128465086ed2d2a213c15d8c7301fe028c463400d8d7657b42558183001a194c7d4858b05d60c9c25084c5097601d403987c30f8a1f24904920d0e06) (ReplayFast.packedGroup 6 0x8bc17282d5097a1f14906948d0466213c610423389520f9438d805b28fe0764097801e82631234078d67115450086afa8233001a008425592ab026203c414584550ad108ce0788131001a0084086848d021e107c11996130146260c439921512d108ce2468175083d03c6006848d00424ad4afa84bd0f8a4834098810d02021b94087841f00a20c9cb0980a301e208cc41b887307a253ac5718603101108ce38d823281e3028c196835b26ea028c372832d06b60b540788013000e025c321903e826357d4006834f09560084955858b0666043c23a84bd0f8a4834080810d06aa0d6c1548051021a12ac955858b021e0f4427682bf050a04c44d281dd0a0e0f4c51442bf891a0afc09889a503ba141c1e9967115290d5625e87c5241a0c0418183b500a10d3e22a800d021a043c0108475097a1f1490681011f8246e41a782a906aa014420e92150ad24d3c2b185c68197015c0654475897a1f1490687c3001a040419692b52a8e176415186e505aa0c0c0288585021a107c7a291812382083c4e4441f8e9a28da20ed19723e207bc84b4021abea00340878020883314cc783441185fa288a1dac285057f123419382bf097a1f24381967113a608e452d8167185d0a262798995130d0a1625e87c90e06274c50f42398ae215d461840bfac5e2bf2010c00d08aa0434010855502021b8c24680bf04721b144b480a32c260d64b118a1c8473268c46c9082817f155422a84bd0f8648243718a71047202fc199863f13461d2414e93dd0b3a3c1a05fc0bf0a8a018c82d4239897a1f149068051891a266a010c00d08aa040424c84bd0f8a1b8c010848d050a014414483272c2613140518239076a1b144b443b5a2ca498448c4289a41a1392142c101093212f43e2920d0dc60084246800d1336014622a833305520c043f3841f07ba0a24362859700a225a471782852c490a264d1895908e906062f480228203060424681010a16268422384411949040600681010302043c144810d091a28dcb3895bb15450a26443810f021a1b84183955b05110ebe2c58371231216a42d583c9075e0edca4a4289891a1d340bad67114d90406afa800d021e0404006818102ea1154246849f09721f143d287c3240a0434254874d19f21e445ce96710c061064538895f14da29ec28a88fb14d504ee45081df03ba06e4029813b004505d624689a10201059e2a093a103de16ba080c00d021e115400684a9030204048cb909714fe07bc0f591f122ce4bec20883d102ce05d423694bc8203060453f84bd0f921e7422a800d021a12a40c083070d2a1234144810125f610441e8837f277e0ed419395ff014625a441184c10a5e1ad42d2856328ae0cb42409378876b2d6c5c08b6f0f160ed2080c455051212f43e4879d0f864824086869506b246d420e841f08ea0e243c984a1064e1e54080441f895205d41e78397004a121a20ed165209a421a144c4a9060e1a5423684730f460f4420e841f242a1904196828910211e8e25e87c90f3a0434246835908de0e248da8793064e0afc3cac1ef22e91e4e5ad8b812ade2dba0bac17528ad1dd690292090952536ca7e8775156d1e4624f84bb0f86482425494db19f253f43bac47d123d1d3624689a114411c7e649967116450606006887d09561b7419992ab29060e342368455030257d42b4d16707a2425c8f1919720f226042b447198dba228477696748dcf37146e18b6709420a6235dc2f705f23152001cac5158e000c561451588861452005c007001517de1ac85f689db13b4a53425584aa24ca1eac47d07a9041636d81048cf70aac3d14127895e049a322c32d0cf518a62188830850b0a14ae2461f863a25821fac62907e9182e19a874c82a70cd40a944f18db613c22f6c31b063a2c5a2e9c31b063a2c7a2bbc31b063e0c745914299891e0a622b6c449063a0fee24783b185f221d21c8c4412ce10a6617c8257889221d20c8cb552ce2349203bcce300ee35820c1c30d007a1ac208bc3531ac1005eb189670801b060c1fc800d03220a6412b897707620fec250831d09761f0c3e287cf2412483438292b32cb60e44afc8c430a36005c32781171902243463b95af1f5e089e2b6857710e1045e4bb95f9094212ec3e2920d022e32cc75085a92b5d045e3278977188657e428d8691063a128425d87c3241203fc05287cf0e0a596c95987c5241a039c1fc85d305f256bc7d7856d0aee16ec30f87ff044e1e4408b87708ba725dc62186032bf20c7425084bb0f86482407f80a325661f3c3828c9104520a849ee82df0ba6194460645d38c06162c91284efa70651fc49b4017801a064414c8257030625dc1fd8391094212ec3e7870509de005c65944ef863a128425d87c5241a1f243ce87c3241203fc0518c430c0657e42e684ef197117362b895ae89df11042c58cc90bce4e0c2d583892ada32a21c8c977094212ec3e78705072233321fdc977164659bc59043b192ee288425084bb0f9e1c141c88a7c84af0a640c8800d07f6173412b8cab063a128425d87cf0e0a596c1d88c8318ee57e42c5831d094212ec3e787052cb61f0c90492b318e218d407f80a30f921e749c18c79071231d42208371075e16ac1a543b1863a128425d87c3241203fc05192b30f9e1c1418984970be2599427795f91886162c30186bb07621e52277cc930542)) (q (ReplayFast.packedGroup 6 0x8426084790b4a128418e87c30c0a1f14906848d0dda4ad427285c688f312845ca800d098211e404180210bb2256c31a87c90e0654bc3a68c41179e15d410c85b70a8a357a3a6c7c70e521f2438187c50ea61f0c9048635091a0794a7e88f70eea028c0528389083a594c3b785750e9a0dd43c8474d8aea25ec670874d17810dd63e4879d0f8a1e943cf83748f232f144408d568edf30e46098b8b0c6230d23a6c2190e93073c320c06d0009176600685a5866a03ac3eb890513cd060e24b948f06f6060a041c3130d2a0cd4075922101063a4223cc4c1004200342d28641299a361c25080eb039618142ec8c4106160a849c994cf08f23a7a302c33501d60c3c0da86990c0919062d284a1004200345ca863509421f0c3e392091e7a1ca4a7e80a32a5e10744de85d919da35cc5e686318122252a2ecc1cb109e304a2d2c4c10042003437692b509321f0c3e2920d0b4a139400645c78b8e095c14c82f718dd171e6f2948d18d9169619a80eb1b0e24c4a468c41036a167e44e825510d913969028ab70c0652e42c5920929fa028c1e68335058e05940ac956b29ce0ae416b826b01ee115449f44c18042044220ec2a12791106e52b948d1541105e5ca94cd29b10fa619e84ab0eca1b5431b859f036a0c4445081de860b296410c8a40845f0b641f493c4827708bc09d42c396aa1f545814021821e0082038c4a108390086038887d004200341618a3705860cbc24f8a350dc2224c4f98a2d172a287451180910f8e1ca44a58a28858721f424682c309420cbc27282e5082e56ec4498b95060a1f0a20bc4a1172a1f0c90484c125662a82182d209240a53f4a5c8ab7079a028c2c5860326c24e0a161cae52b7658840784071804200340388a33146a08fca808a36847f1124246849f08fe12d451287c30f9248143818905143e15d432f8a1d02b20a8c3a1820305864b62064c48d168a11fc5bf407180420034197848d094208fc2d28071060a18c4224967101e212e452b84ab0dba00743e487c70aea1b5454c87030e02180c32d865f0bb628fc1548a8080e312842ec948314d22b8c2ba8b9508921f243e387030e521c0432f8a5102b20a8c3a182e5037606f496c80712602190454880c90182171a038c3f905ca4b6498086030146106c20b865d01c2038c8d6914722ea150404780708cbf086441a45d995ca299c57092b5134615d4224858b06ce086441e8a4e8b4b1284246800d0bb20c14318844901e212e440685a48c6312344858a9e860b2a841828ae08bb32414a3a8ae4847f1284006832f09ca12643e187c50f921f1c904879d0e061c04959823f153e11243ba8389153255bc54a423fa40a2adc301920929fa028c0da81a906561a44073953511f6176422486310aea08fc51e821927422a1211fc5750f4a0cac34880e7047e291c28a8a42847f1d8c3a9823e8c6328e452a85430cbe176c52f45d98ec61d4c5328a8d149a15d411fc219046e08fa2e3c89b003d16be03093590ace39722d2c32f09561b7443186d50b3e180c31b87188a5734541828cdc893312845ca4411964a50c459940218042003443e8499146e127cb4a968308221fb450f449990fa1284295849924124acc2b482a5058e072c53445698396295a295c4a110fa0cbc0da87ed09ca213c54844e589421234ab5927c89830a947a24499891a49f2010c00d09321304224947509ca008450f44e588921a5c197848d0d9259c43e2920d291a530452b8a550ae24ad44d18229053a0c04013944a898351d451981f914c9126634e86e3001a12342728449097a1f0c3e2920d093252342608a1e89334834a608499146e288ca71850b8dca2892272c4e515c6127c0e58a6489cb1a744c644c18892123436496710f861f14906948d298229a452b8a55053a0b1a24cc1b5065e55ac0788a9109030a740304475842620d2219c32102961dba098c7c3241204c21c6c4ab06661b5431d8637071a11cc95587b3114206e44d6441f81e611ac23682ab264217c4183896713e618c416e868b12da14ac213441d888228121daca87140a2a5a1aac4892c1a0e34563434f89163132010c43302290036010800d069e043c539434f80420ed41aa8489001a0d3c33e841c869f0d3c0064355883e0084006810d06a9107e006841f10fa0ed4010834e883f00844d49671083e0ed400684a9004211d469f8d3d0dba19f4431846d08aa26cc2b44475801a00841da834f2906043c562441f894212e43e296130042003420f8475021e2a5a23ad20d2982028c1da8021001a0d3c31f88fb021e2a1a20fc00d0042043c56143b59342122c01083b500191076087960c876b043c55e4355821e28aa1a7c10f158d0afe53294e314ad0a2e5c1948d161d08ce51a84111c6104c69598a6c82030aa444f402180420034098810d021e2882010c00d004204c443e8101021e29fa080c00d02620404087848d094212ec3e192090465040624684a109761f0c9028ab70c064824a7e80a3001a040409888fb021e128453e884f14d508ce7e78a6c82630034010887d026212344d0850a8263003401081310466043c43e810d146d08ce0068131021e04343a6413184660034010887d021e221c0984233801a0084119810d10fa043c20f4233804200341968635054a1234b0980a326ba23ec250810110fa043c4d08ae5052a) (q (ReplayFast.packedGroup 6 0x86097800d299a0f4c0978021001a09dc0518109102651d49b4860329a205241ee82f72b2227c454f43dd94ca112425e87c30ece035452b43d3825e0084006827701460424086881307a64da430194d102922abc22484bd0f861d9c06a8a9287a70034a66812e879312b41ca83d6857f0bec11180912a8904ce09981a6825f003401082bf025e042440984c106764ebc05181091026123424f831f2bf212ec2c587c30f9e1d9c38283c92bbe295a1e4cfa507b904be19d93af018a204c24681b524ce07fca09858b245e002cafc812e8017204c076800a825f204c0da833b275e0314a09926702120434374859b010204bc0ee857f09fa49e428383d315750afe0108109021a2acc0068021057e0f24084810d1026123424f84bb0f861f1c3b3872915261b3c192858b09de2ac4552844706764ebc0518109021a080c200814905ca09bc07180e10446018c0458a8314820ab473644ef839629621e4c33b02120434933858b102612341e48ab2857f0084084810d102613bc15f800d00420cec409810d275e03140da926703fe504c299922f05661682005c31110f2076400580808b43020409781dd0f32069a277c48d13a1130653482f715460c64426834687bb0c7c13782bd2aa90f263678a92857f123415f82f707ba0f2457143dd85ee12342d042bf94d2299422482be87b3127c18f8256879327fc18c8aa2875f04541ec881e8527125c481833d09564a8410282930c760b940de82b7007a542a149c313067a12ac31b92a0845f4a84a2f8202843f0f7410f417b82b2532c478829282b70d6416340f5866a4b82010c00d045e00840bd84bd299a2daa010c3af01ea08bc260800d004253340ad4271861e48e4208857e82b71f3c382861f2cb61f1490687a50f3e1f0c9028271079211dc2a995df15ce2c3c24f86c10b16056ca4e89c288ef577c57f43c98f9e1c143e2920d0516127c1f24271891a0c3c91c85ff059210442b395af019209c499089c3033e22840b4c169040509c62468b2d088211dc1b88b2881932cd42a9812d15f100863e787050f8a48343e18767240a0ebc07a822f0982008400680c928ea00bc9b48603082e53447db8149057a09c2064c6eb0c3e596c1e480c918062dac748845504a646e220bc21b1601104618781b512f90b260da886c8193187c24682c90b9a03221f2c3e51c16518c7db43e59602072c5a243c988222cda1d7c021001a0f9420b83e501ea00841178b39098200343e187c50f9248143cf87a50f3a53345ab94d9064a1b045a6800d16920dc4b29848d075e11dc58185750792119c21f4477862648e47488567011627621d7cb4d2ca62d2425494d9091a1ba44a982c307020eba1f2c0f5004208bc0068b53089212f459c8b530f864814a188b570f8e1c049b4860313d22d2207ac00d07ca03d4a66817b972a21240bd40f587ca08bc246800d0fae12f425d849f01e90f9611784c1091a00343e287cf241a1c141f285cd0aa613bc31a85ad0106256c23b85bf84360d2a23bcae7161e182c23b45ad8c6a54bc57c44ef87ca1f14906848d0b9a1d8c11784c1004200342d2824316fe27c45864479aaea3a4223bd56315fd090e19a80eb061e06d44369239024600040ea856724420884ad7824316fd0f963e487030f8a483411784c101d6008400683e50c6a11dc5aa8083160615d4a978aed043216dc2a28b4888ef52347188b0305fa047459343e5801a0084260822f0b4a1b5a1bac6ef0e1108be24684a1097611e425084c1091a00343e187c50f9e48249068705256608bc23b831d097e1734328965b07ca30c46088497120659946198c290ace1dd4220838906ea30921f2c0a309421f0c90492b3061e06d4436923912fa159c1f284970c560c5474880390b5a4c840cf84ee8b5b12843e192092566123466f8cd519a21dd4220838906e90f9691c81b512fa15fc66e855d245e080c254936107c911de117847909421f0c90492b30042123400685ad10b2308c2ba890308ed16b611784c108f212843e1920925660084246800d061e06d491c897d0ace16b424b862b08ed16b62b384a10f864824959848d0afe157474f84779a4e3474220874c845f130423c84a10f86482495987cf0e0a1f149068021091a003423b831d0b9a1944b2d822f185e30c460884490bce154c1898b890b5a1dbc61945ada40a1adca5c83cd0b7e1bac2d58455033247b2295c5670b5a18cc487422f8f8a483425087c324124acc24685cd0f9e1c1400681b510da14ac24b85c7045e4d9c47445c7801a0c74b2d84a124124acc1598cdb089251d42df8cde8a570c74b2d852b0aa648bc5de4477898211e425087c324124acc3e387010f921c0c010848d001a348c224847710b2308c18985750cbe2ed42e38d1d0e9a349c3b7c33d26d2168c31bc20529ce18dc31d815b05ca06f40d1826b007a277a3a6c7c324121dd4a7e838906ea34622e3c4a124124acc6918449056616fc69393690c064f342a08d188b7f1adc37593ea88ef12843e192092566008423c84c101d6003418781b510da48e44be856709ca125ca3a8d2711d253f49b394dd0b7e1154051847689cb12843e192092566348c3e2920d1a4a4b242ea8d1c88f3128424684bb08f20c74260800d0f861f3c9048705097e596c051860509ca18d40e9841d2bbe154c5c344e5801a) (ReplayFast.packedGroup 6 0x12341b1843700ee12d43e187c50f9248143a987630e0626ec58a860516060b0c2ba849706260d9c1d78aed06f22c9c11485f12cca0a849ed43af82b2234ca97437985f6086409281cd059a11e21b3c60516061bac5a98c03291e197c2828aed0b0606f43a141cf8432073a1b1c49f091a2d3c4c5832b19f22e544d084c51c1a180c3e187c50f92326c2c592090ea61c0c79e94fd1876028c05285752a7e2f1c10c865f1af210743a48ce6860b043c06241cba91a32fa078cc8b25662c6a062c0c501e22aca0bdc2a10be23cc4a8280a1017a4f72078c48d00060434b248ad9086e12e43e187c90f5e1c0c51b8e6f015e00340788317057629fcb4a8ae52b7624145718a690aea197c52882a302f6180c7ef8ad082b70cbc0da85ae82a7084c2a19175253245da062c48d0006127c0628111155610dc25c87c3240a2484549848d093e10dc25c87c90e061f0c90280ed066e2684537815b14b213bc2ba8ab10d2a072c5578305061a08a471c82a102a618740dd889b06f10c1625c87c50ea62a0c1b184010e86162c182836686c706a411f82a72a5e05643ed81a4847f296417d8a41060a0f4a0e5c7cb0cbe162c52081590405056e24689a114de127c93389050b162ac470682bb2d29031624f848d021a056c21b84b90f864814062848d093e10dc25c87c5241a01dc4d08a2106c6287c0e58a35047e56ec519436389022414119415b821a127c2468a2f172a268467c87c30f8a29dc3019209240a483419787d929fa4acc1e6956b14c216d40518a9b02b20b5c56b88fb02b629247418a8881a350dc0684355891a242c54d434f82122d3a13ec42d2ce1092e59395a9169904be2b48aa0818b01dc4908a2480ef0cac73740179072005a010ca7b15aa003451940179a9259c45bb400d864e39ba001c077001a5334125800d0006042403b8017004203140978c5705ee0d3a097c00d004204bc001801700ee092c0628109093e09f417b8b05075e0d4c626427d893e00840018017001a04241258077018a04f413e844106a90316084813d018203143cd834686ab122c43a434f827a2d9c69f82718942398209ec31f063a2d9a060c635066a03ac18582a102a608a4990841d12f2187401180c103c64fbc09e801f04b606ec12a424b801a000c08480770496240c74f859904e1092e00681b500060c3c0ef841100ee005c09780210496020c748857b0712022c1a782f50bfe05a46698b2b19f6128405684410a7105a699089c30046067c0b4434f87120d1c3be878524121eac1d9849f06a609f669a94f916b9092e0da830f03be159c374824b0712382469e8b65069e128417a892d1a0608749178be6849706d418781df04e2157426a82c9000203ac19a86352ae20bc4920824b04fa23bc345434f9a7a2d94a7c8dc4818b0bdc17a8c1480ef000c0848017000604bc010800d00ee03141aa844906c60f6417b8c27160a0d3cb3843d9871227fa1d9cd3f104a2d9a1b1d4751d221bac474883f27d50d565b18d3b06aa0d8c25082f5036a24b4680821d245e2f921b1cc5305ee0d52062c021002e01dc097800d018a233c1b1438986320c7459e435596c634ec2508117863a3982062c49f063e031424782f90532111c7308d3a818b370469e85b916c901de001812f001a169400b8003025e008437692b506c6127c18f80c50d7601dc08b8dc11b5e0f6208bc48f28c9031609786ed001a0cd40758021036a0c3c164841104e2077c0008f350aba48842e092412ae20a1c13e931109b2135a03bcc530532315200bc003025e00841aa800d004204bc00b8003094201dc33f9209022d01de250863500ee240c6b5952f1ac22f0c22083530f861f243ba879d071235542a28063076501de2508d6900ee5a0c61b40779ad203ac08e8076802f000c084812f0042359c2248b4b002e04bc0108d67018a30dc2608d690bb2000a00bc0171a35045e3e18116818b000c0978021018a0d560848b4a818b000c187812f0042359c22484a1018a346c05683232ce21224a6a8538818b18140064081abda59c468d400380060034010847f06aa0cec40993af014603142cd83dd14ba02043bf920d0b420454563895515891686010800d06aa204c23f833b275e028c062859b07ba02043c287ab093e0d4c55e459b952e06d40ff9413029248bc4518a86897b1a5419a81b506221ddc077809688ff00840978aa68007008409783551026000c55383dd01021e143d589a909790f7617b8a5c81033edc2df8c26800700341aa8081001a00840978003119e2b1a001d60d06aa204c010812f0d6e000c6b3847f1a350ebe3e187cf24121c1433f865107b90d8e6b58b67063a1b9a1aac111025f0434010812f06aa043c43e8ac686ab043c0108a2b001a008409783552c36127c25d87c324124acc54b4355ac36127c15282c724f904be087800d025e00841aa8b6724c61b743858b65075e2c121aac021025e00341b1844900420d54b38800d152e1f5c56343639b862d8c931870b09420d8a260c6c924a604521b1cdc324ba5a0c629412f821e00340108a2b025e2b0c2dc8a96825f54d45618449097a1f0c3e49205058e04bc3a783cd053a05245438a5d148a08641b1444796c611fc59e43b5957a11041da43dd960a4acc61343d3824a0732097cf3d1455020619d8813036a0204188926b2881)))) (q (q (ReplayFast.packedGroup 6 0xc06280c9009e04742468377093a10dc25c87c30f9e48243829647021216fc58744b582122c3c3888b2286ef34341bb810910ed0dde14c84b52cb504762468377093a10dc25c87c30f8a1f3c9048763241a1c14b23811d0989090e114829f025a09649fb87bc823b03ac1f0810909a60474041824289a72c8c4fc8afa898b18141bb848d093a10dc25c87c32412591c3e78705097a596c0848576897b042459b437785320ddc1138d0d1b9a0d4c3e7870507c2154c5fa43e1853e04b491784e7036e09ac0af946c86ef181430d429982125922113d65b03971e143d581ca809f000c06280c9091a013c56c849d086e12e43e787050b7e29a20e5c3531b99013e246804f15b2127421b84b90f861f3c90487670e0a591c0e58a3714fe2a8c0da833b063202d40ff8fb7029252920e5c49d086e12e43e7870513da2a8a027c48d039608a456c849d086e12e43e192092c8e089c0278695146e23d453f404f891a127421b84b90f864824b2382270f8a48341148a3714fe2b9447a82f90d4a159c027422789721f3c38287c70e021ca4114830904ca07044fc82270d2a28dc52886ab066e38e4096829f0f7a0ddc571422789721f3c38289f906361f14906823503822b942ee829915c505ee114833701da21e40db83091e6a05ea0e5cad90396123424e8437097229fc3e787052aca154c52841cb891a0c6c56c849d086e12e43e787052cb62a42064c0c5091a072c21b88dd0f9e1c1418f80c9044e0f8425e95df091a10dc6fc861900ee042458044bd818a072c246843711ba1f3c3829195044e08a406280c903960f8418580eb091a10dc46e87cf0e0a37e43018077063e0d0426284bd092e134c19a860b0c3a138c0c144d382122bf225ec34705f212f2262c48d09b112f60848b0c87c3123421b88dd0f9e1c146fc861907c2465452b43e1891a10dc46e87cf0e0a0c7caef8229091a10dc6fc860300ee12f42698695061a13142f882a12a0a287c5298e1d07c238e2269c48d086e23743e787052c0a5552262c48d086e37e43048a648397032406280030396134c2629195093e30ac5ca87c3021248249598b0689a7134c3c287ab093e0d4c56441cb818a000c26b84c5044e031418f800303961104aef8c58839708a4185831f110e11fc19a80eb0c3a0d042468df90396180c24b81830c16138e37585f10542542a1d8c20d035618920e5c48d11ba1f149068df90c060c7c0e5860b0762500ca46821717e50ec618f849f0762318a0e5c1cb1811135e24f84b509a70c7caef8a6088ff577c60440f194c215e456b40c9844e031400180c908fe03c2260c12d2a1d03c6078848d086e37e430c88dd0f9e1c1418f94590b1601dc25e8553098206d4200922f15d5130664784bb172d12f624684ee89770ab42f8898681e3127c24684bb021213043e187cf241248143828553137603c40da922f1772138cb388af28977127c2468b952bf226843e1858b14ee4824b2b8861145d11fe0648695044e0314246800308fe10dc03b8df911ba18243e187cf240a1c1425d80eb244204242468553137625fc4458b1e8977123423f843711ba1f3c38287c3240a37e4304822906120d042a989bb097617c444582a107a6541425e8a3a897710dc34a86eb089e3f049108a7a88ff11fc084808309821f0c3e784bb0e0a154a260c49f172912ee11484d716362e7c14f86d1245d11fe2628695091a12ec22488870aa611fcab2888b197912ee34a831f11ba51643e1858b240a26ec2a9847f2ae229da23fc777173d0326062800301920c7c24f848d08fe10dc03b8df928b218642c584d513422d14b2b8c9088ff0c7c24f848d09aa351c6e59671134251645ba8cbf0b16595a064c22704520314184848d0006134c21b80771bf2237430186090f9e1c1425d847f09820a84798922513120c2411a8001019238e44348e1c8977123421b88dd0f9e1c1418f94590b1601dc25d84ef886e136646e87c309af48144dd44d3893e131426984d585f25a52269c48d1342154c65f956517e5131624f84b4898304245bf44bb863e0d1c17c8a7d2cae28d221fc3c5087d089e0628003044e12ec260848d086e23743e7870500ee0c7c2628477021217ec17b8a54898b123421b8df90c3201dc2628109164a26840418b10898b123421b8df90c12186418f94590b1623743e78705098a180c54089a10aa629aca978a3c898b0c7c2468cdb1342577c2a98c7f183a55c45d744c189760c7c24f848d13422e54afc8c7b0f861f3c2c592090e0a577c60c8905036a335c20092b3165d12ee24f9563096b1e143d58b94844f03142468003044e10dc46e87cf0e0a558c03b84b50976042459a44bb891a11fa25ac48d086e23743e787052ac62a3c246843708ff0c7cb34447985ea085c0929511059a08f2113c31f093e123462184bb2bf2146c3e287cf241a1c14ab189431a160be414c8e0b0d4a089c35144479c720a842b0927b1d810f766019405291d03be077809c87b307c465043d38be2134a1e6cafb2ce22efa1d9c6190f690b0e48985f127b50316062810900060314161810f29be35f421b848d096a1f1c3948b571cde0aecb4a8d8706c7125c18994d5060b10dcaa842c3818a000c18282c30212127c2468363086e01dc25a8b3906cf4a943e14363969e242c68f42c3860a03140018109093e) (q (ReplayFast.packedGroup 6 0x5c08884b3067e0c242468edd04a22aac24e84b90f8e1ca4027812d09060384045885524fe05044d3803d045a510a0a0c33f096649fc72692b7081e52b4734814104c1013e246849d09721f1c38087290f861d9c15b804f016a09f45cc8bcb064255ec21794090116172c710427d81c2022c13e404f990a348c0278bb4845b08b413042518222005c76e8003217e12343768715256e52b4734852f004615fc2de827701462aac24e84b90f8e1ca4128812d243a510a128c2b704a229020a9c10f02a509f68a4927f1381054e086801728ea000c067848d02a610dc24e84b90f8e1ca400b833306120bc451280b504fa43a41ad82a901c6484450e817f21b109f60a9848d086e127425c82f1144a02d400180cf0f8e1ca41ac8299019e09f450e4299a1da4a6470c427d81c6436c876818b253243ba0a9c10d000603161aa8a2e810f014400b8003018a021c0a9810928ea123424e843709721f1c3948377069e3a440458ed702eb32140068b3882a7021c08480c99a3e123413e8b4e810f123455580c9093a10dc0da833d09721f149068a932ce2289c076827703fe0a6402b808710f103262468aab093a10dc06484b90f861f143b387af241a2a4c05a829902ea1b6c38a86031fbe054c6724175891a127421b84b915261f1c38087c30ece03242598edd067e0acc0ba8ceb18e6184402793cd2d7a2ea20bac0b502a618445574153a42e0c8453740c5818a043c028848d0006005c0a98437093a12e43e38729060a1b7408680cf02ea288451280b524ee440422980e1042614c417743058006054c178810d0467123421b849d09721f14906823285e312340bac437001a05d20a9c10f06aa04345174051802e1a5c028822902a6120491088f501d604420a9c051002e1234001815307860d4c24e843709721f143e487c70e061ca43d28017091a0f8408484c505e25034748808b29a6172c4878567060a2c545a9847515d90bc62468109098a0f8421b801706721a5c184822901d60bc40db83d9097a0e0415088c719e20964783816b04d50e061ed849d0006113c3768fbf20f21d1c1e2838123a912f61f083390d2e0c2411480eb05e206dc79a8139023612f49ee92931e0e05ac299826b1de21b6225ec2a1049e1bb479243538672123464d83e102122f1c5a7961f1ada1284b0983530146231c6bc84af009d0f0e0a9805100062aac2468437093a12e41148309002e0ce41e1864d097a03b42598f35039629bc557804f1481072e1148339053e072a262cb4d001a32621e1c48d086e127425c87c5241a08a418484bd096a2ac4554857107861a7c55785cb108d12f624680c8896b1a5c1848e39036e04dc05e827687b332840068b5483971ef401e863d02c24a4a0a9c10f00a2072c2468437093a12e43e2920d053a08a400b8003023a1b9400e810d079a28840108a350ae2054c34f8f1514390f36246849d1cde003415d828bad2a29f20e5c051053a005c001811d021e1b94086828b172a12840e5428b891a000c53b8ad508920a2cb098a2e8517000c56a8449002e0ce405193dd0c0629dc3e3870104521234010865b02a6172c3de8a4880a30144062d475002d014600b800300a2043c062830f05160424246849d086e12e43e387290f8a1e941bb834f01a63a442e5808b2b520c145a64377964e0034639434f891a127421b84b90f8a48341a7800d109e32821a7d56116a90a2e084848d093a10dc25c87c70e521f143d2828b1d22022c1828b53164e089c5a6428b893a10dc25c87c5241a25040068c7307b2327a062c3391936339c062834f06721284093884f1af503161a790bf1af21234250953709721f143e487c7241a1c0c38084af298235ec4df84531ab215040b3852b2321014600b800300a20a2c0624375889e430a145c48d093a10dc25c87c5241a0144086828b2a820a66541956115610a2e028810d1506123424e843709721f143d28aaf044e2aa2032c37500c9089e2ed95a8818b04345554051891a0314064811d00a10326513800d14dd0146028848d093a10dc25c87c514660c0c9068a2104661b7400e9547143a084c2a1919727ae466a028c48d0042123424e843709721f1c00687010f8a483419c80c900a103160628b95093612845a7953b039759cc5b9411d86060472062c7c50f8e48343808aab0606031408ec6df2ab5031619c8ad508920314064c6dd095e047c36a84cf0996180c38c40c595ae1234421404f8f8e1c043e487030a8600b47c893cc802f013c06480c5091a000c08e80170396127421b84b90f861f3c90487052c8e04245878a03168d072e63282f710f635241a3877d241220940848b76802f12340e58227036a005c24e8437245e12e43e787050212154c1e64227844e005c24e84371cde12e43e7870502121c7c4f68b46802f042400b41cb8396089e084861e839712340e5849d086e39bc43a82f50979072e6868299044d047602780c9018a1234001811d06ee12d40e5849d086e12e43e187c50f9e48243d7920d0e0a591c11480eb066a0c2c30e8109161e0a2c24b84c517020a840f1966529fe542a262c2290696085c57d829f0c162ad430180a3080e2dba0e5cc65053204240e582f710ee0d1a25ac11d091a131424e843709721f0c3e792090e0a591c25a44c5891a3194660861b05320bdc10692ac86ef) (ReplayFast.packedGroup 6 0x29b2059c3110165031618c877b1f6d02f619f80ed0d2e0502059c2291e6a072a054c021002e000c0548ad7016651d453e40b3891a127421b853d097102a601082f901521274b4a40a98006005c010947514ee1234286877f241a1732043c7cf0e0a2a841e38a8e8013002400389c2809f090c5b6404790de168c2e293688043013c00b80030042021c05480b30212123424e843709721f2438187c30f5e031452c80bd152602d40238aaf0db61c541738aa8808f02d42ba848d093a10dc25c87c70e021ca43e487030f861ebc3b3865f0c22238406a93cd01c6102402385251be6150421240bd8aea0c3419f80ed0d2e08a4aa08e39155e197c520829f04ee238453781bb0c3a182c05e863d1135031624680c48167042455540a9891a000c043801701520084059940d217e032424e84b90f8e1ca406880e516722d4c202957a81cb005ca06848d000642fc24e84b90f86482406780af1c6a00ec227896f21ed0346001848d002e008404380a90166503406490bf093a12e43e487030f861ebc027822901a203945a98b4d0aea0f6c32f8aed053e03f458a860b1f0a2ad207ec575041e2752072c48d093a12e43e180d10f921c0c3d7940d015e03942ba9369025e180c7ef8d710cbe2f12072c48d1cde0b2c24e84b90f86482407e800d015e039c3e287a50f5e327c26283db0f1210ac2ba87730c1a0eec21f83cb1c5103463d7848d160602bc0068c0118723de43c440c98006021c00b80a9004202cca0690bf01d60c34027848d169e30ec6bc84a1019212e419c82290aea1f24381865f178e0a7c0688c9b0c3a1e340c140d18aea123425084b90f921c0ca9b81671ab102ce04381108153021c010804f002e12340018111061602a424e843709721f1490680b30452034415088c70c5e33c4268805725fa050c12e860b0b960f642b8869e81a3000c00b80a9086e123424e84b90f8a48340728b0301a20aec73740e58dda1234a46926307b10346b4a8c3e8167123409840a9969e30ec0fc8d7a810f043400b8021009e000c04380a9021e1b7421b8333016603940689101016a142a072c437015e1b7419980b3220203464f9844e81670c0406784d104520a74aa395088153043c00b80030b0a0ccc05480ab8dbe27ca054c48d086e127425c87c5241a1f0c9048051015e38d405480cf0472114c87e40a9879a123421b849d09721f2438187c5241a04bc054948d15c215d432f8a4e8153123473782bb093a5a5453340878042013c00b80870dba0ccc4f98017010e1b741808333000637242278fc1095e048478d86d50d5e16742cb83ff0b060b947348509053a096a043c003021e021a010c0210212013c010810f002e1234055849d086e12e43e187c50f921f1c3b387530f4a1c0c39480d102a6061c5a98b03164e22542ba82fb0cbe2bb40328b1526d204bc3018b3929a202d473c40658aea5244107806b00da4e84748808b01c2039405980a900c9061e24680210156127421b84b901a205d63e3872906c5054e00186db1806523c2e585ef0b06157498680cf049610dc73780af062e440433286d281a31234055849d086e12e43e2920d009e0084087801701a238fc098c1910e265234b388b0281a312341a783768157013c010810f002e000c4c58ce7169e30ec25080d11af6032419c8575172a1f143e487530ec61c0c1bc8bc7095e04bc64d89d30b163c6c36d90bf015635e2097c15929a102ae2508b950f8e1c043e487030f8a1d4c2ba82fb091a584ca9b949113a60294055807300da162c2c785930dfa1b642e795aa81a312844274021809e005c2468003004204340688aab093a10dc25c87c30f921f1c3d787030e521c045418a590aea09dc051812f24c64da436d8603155e10249e6865f0a8203840718517011e4b5a097c0a30f8a29642ba8a8305f61f24381875314de06ac10789d3141a08fc2db81cd0b1614ec09193071c990086010811081a3123455580c5893a10dc25c87c5241a27aa010c04f002e12340018333018a127421b84b901a21b7425792631e361b542c5859d0b2e0084796812f001a0a12010c09b0c06005c00180c50dba0c1c2468437093a12e43e387010042054c0989547003a39a498a85830d5d04c6227830728520bbc89793cd030e2262097c131144103462468003002e031421b849d09721f2438187c5241a08cc737800d2ce20aec145952b29a25a540978ae114ce2a3c0ac85750cbe267a062c0870dba12bc04d80d102a654ec0624153942a0dd2068ca8901222b22043ca2f09422e543e2920d0b6a2b5a028ca1f291a28d2027c051010e054c02781090006587c0758017091a032424e84b90f861f143b3920d01a250340c88175036a0cf420881e1040905d62468175016a59c458a85711c621a7c15e85cb045a2864576422d8642236a068c48d093a12e43e187af01d61a5c068833d0592487c9e282490ace3a4427286d681a305d426280b52ce21e243088b52809f01440438153002e000c088804f04ee0cfc0768697045a06d4068422d9dba08b409682ad0339094618486970db617c438695d50af613c2116cedd091a2aac24e843709721f1c39484831482038c11691490cde45d40bf9146845b08b438a8673130108b63428683204e5952027c01702220cfc07686970006013c0a0c1b501a209da027c003217e))) (q (ReplayFast.packedGroup 6 0x3940c88b5e81cb0c7c24f8e61125a1f4417982f705ea08746568c4f19fa13045f0407782a602fc0dd815700ee042421b801701ee0c7c07283d3011603f4473804f1bf251643e786030b2a1c1458b85530c162bc207ec43710d5039600b80e501fa2cac05788ad26263d2490486030b2a1df463b86510aa6020ca978b8e81fb23f447340f7886e2d2c0b388ac80ef055c00b80bf0376042421b80f701fa01dc6fc860916c5055e00b80bf0376000c6b181cb02ae07c60848b5e82af0c7c00b800303e233f445c8da90882055caff8df90b2a028c301841d195907c624f80170006558c0f0c7850f5622fa0e5c003017e005c6b181bb02a636d40848b5f0fa232b404189f1189d06ee0a081bb086e02fc0a9801703960cdc0f0830d04520a84553961b12da161c6fc41e1802e586c02787cf0e0a2a9cab18a86839710dc24f81cb07a6022c51580af065614e20e5ca2b154e23f454341bb817e005cb0d804f0f8648145618369154d02fe08680be830f005c21b849f030e116424581bb01e22cf20ddd2451a69061e03b804f06ce2cf205fc10f002e0504b0d80be82a751740a981090006005c0a98191009e1f1421b81bb158a48340c38aa6837704340a9419182122afa0a9c0170006054c24795f31b6e22b421b8167a412276a0a9c01702a6059c21b8077009e2d943e2920d021e2d2c0c3c31f0e7656bc2d4945882cf005c24f80031b6e2d7c19581671ac60be4242873b28ca3984656821d189e34dcab28be082cf043c0a9d60d002e02fc0a0c01700062afa098c3230c22200207ec5c3277a239a07bcb4b277a359a078c921016a0eca072c077009e2cac3e787052ac503460878d6281932b140f88a86817f2b1c03b8a2a81530e446d44051816a3f7a023c2f50f0d00be19989f2804309ac07b4017891a000c00b802100a200bc023877f241a173408487850f560214246804f09322dd2023c0510212000c00b802100a200bc023848d0152127402787c30f8a48249069647017e503436d80d124c63cb4a4340bf868212342e683e51c7e02fa054c0c90d3a1b6c93180a881930d040648e0b0a1a039471f84d509422cfa072c86708fd0346b2d84768193318c3288b74817f2c3438880be8153219cb2d80a9281a30643888c7a8153318c3888cbe808f0144084802f00a2008400b800311660324246849d086e12e43e192092c8e1f3c38287c5241a51d402380a8819322cc246947501921dfc3c2920d0f56126406840c990ce596c0648b9509422dd42868b1a819312343e2920d019203462e68b7481931f1490687c32412123441284bf0146173468588c71a8d02a62e68b20808f123424e843709721f0c90496470f8a48343d2831b13f2596c02384d513da2d12023c5cd008d013e24e86fe808f2be40278b34805f014408480510042005c24680030192011c054849d086e12e43e187cf24121d9c3829647005e03141a58417042a0344097821b0aa62b9a017cb0b0e22086c2a98b1f005e04bc57b40a9891a02a422480f109420c74b3884b910ea03943e782f70e0a30ac0978553172103c64f88b0681cb12e443a87cf05ee1c143db8c08815312346308b7305ee086cb424047862603ac34b848d0152127421b84b90f861f143e792090ece1e94382964701ca03141a58215008e154c5898ae907c22c441138b1881cb1a5c0728047836a0cf402340e58aa62bdc2e98b1f11fe08540178339016502a6246947510ce02a407289f71635039622484a12ce212e412b87cf05ea1c142a9834b042a322c63d83e1173d02a62468b73197a12845ca82150fe21f3c49682f50e0a35142a980a88193008400b80c9091a10dc24e84b90f864824b2387c5241a0d0437692630ba2188a064c0210682005c00180e50dda498c43380f101923182072d47510ce0394078c5e713fe0be410a8cbe81cb37745b982f909425a52071c29f25fd034610d8afc819337742bc8cbc809f0c3c02740a997e20f8468440518042005c24680030152014406486db24c63cb406882f701c6127421b84b90f9e1c143888fb714d9038e17b848d153629dc7db821b0f065a143818a2f1c76274a068ca6114a6295c24e8437042a20cc25c40c98152008400b848d00060324068849d086e12e43e787050b7d03464f88ad4819312345308a65086a1f0c3e792090ece1c14b23834b143e08542a989f5147224749b485a3025e028c30182031cf2295a028c0a90042005c24680032c0a0344071849d086e12e43e187c50f9e482490687052c8e01447db841b0c5e39342d180c90636085422d40e3ac0a0d040788a7714c22b5ca4688210e0a3edc71f8a9a81a302a401096050682005c246800301a2127421b84b90f8a1f3c90687051f6e106c0718e3f0191038e18d871104ae2992068c34101e2232c53b40c9ac56294a054c021002e123400180a901c6127421b84b90f864824b2380c90db603440939263067e2882064c48d01c610dc24e84b90f9e1c143e287a50f861d9c2a98e9501da0cfca3a80e514f60324535822714e903962a9831b042a596c2f391fd153e2a340598a4c81c70d04071880b024d038ea3a8a77042a179c56a40d1891a10dc24e84b90f864824b2387cf0e0a1f143d28311063627e4b2d821523fa034419f954104a22a02068ca2d144628941218a1c819329ec51d80b3018a) (q (ReplayFast.packedGroup 6 0xce4ac0413d86ba1b62098c33925264f7420c86d8820b0cf4315846b0eca1b542cc8104824f085453c41158b2e06241ae811386620d8207ec21d042a2e8207bc1b728fd03c6231968c81cb57541888621024e22ac16e80e50d66060435740e588da15ec45086ad020a1722068c3b90b1e15ac0d9855a80ef49fc03b854e818b165406240c9819e43a2062c82b0eb620a43b588ba817f0cd40ac82a7014255ca05ec84b286502ce18d822302261c42055d22b048902a60dc803c810f0b7410f408189220dc42b387cd07ed01de188857d09fe1ad2038c4a70e590146815878b0d35013e0b0946c805f0acca3e401993120b944d7401781d60c3c437400d8fea1db4219400380ee01c400c804f005e003400b800300a210dc24e940d0212045404080871d22022c2a380e116c62d7439286110f5e101a043c437169603dc6b340819a362cf4202886a80a3503469b8db5021211245af88b92ce1013e04080710032003403b80170282127404386db1c921c542448603009e1f0c3d78050810f02cc0a08081005e01c403b801700062b0c55380870152086c52e40a9817a085453940878c2202d421b849d23fa03943be845924310206088802f821e0434038801900ee1b74b0d800d002e000c0678a97010210dc08a9101005e113a040c0a916bd0066038800d002e000c00c808706160424055849d086e02041c480bf07f62d94b38886b0912535205fcd3d0ef22cf2055cdb71a6e358c5af884505f209c2043c1412c1a006400b80b3158a013c3e78705002e382c5534019803201c403b83330155006600680170006006405f80c50192042405a8437010e116424795f302623702064cd3d091e042404340c59b6e34dc6da848f089259c40f840bf821e006600b800300322afc059960d009e1f3c38287c30ece2b0c0628aa68167005c0068a96810f013c3e19209086e127407e80f101020be41c4825680330434b068003002e003400c8d371b6a1124b3880be80a32a5c0288abc80e3003403b80170006021c038810901661b6c08687150c062afc5438a97154e02d41e394f1246902ce04380710212003400b8003027a2afc5438a9704462a9c18c83c70efa03445614071810e003403b80170006033c0388313092e043c06486db016610dc08a9101089a43d2064c017001a000c0598437022a03246698b2b1a0203de09884592ce10326064838911fa596c59e8b630efa088c068c767281103265a58d1b1c36359a059cd3716be33f46b180ad09420bd43834071801a000c00b8071093a0ed451540719a6e2d7c67e80711b51021e05981092c1a02cc00680170282013c3e78705021a2a9c0438e0b152d02ce059800d0006005c064843701ee043c040838901a1045605a80af167903de6698b2b1df6340a068c437093a23f417a95f310e902060408b4a819336dc69b8b5f19fa0bf405684a10e0e0342059c00d002e000cb068abf003310dc5159671152d003600c81090019006607b80c9001a03ac03b8697002e000c00c940d01662d7c5a588e716c61274072821b042a059a059c9a90d2e128405981152442055c245963113c231320abc0af094212e473787c3063a1ebc6b08f791fbd04560ab92090efa1f0c02796310f6e32aa059cd631b6a22e405980e4803303dc064800d01d601dc34b8017000600645af8b4b16ca57cc02787c50f9e483438281150a1a059e5829221162d00660648229001a0c2c03b800302ce18bc4638cf10542015c06692fd00324fbc2f581e682cf128407b8077002e000c0b38e3f02ae48243e1945d009d059e6db8d630ada36d207bc10f0019032606480f711cd054e19c86d91c4e0a6a07bc0c90916000c00b80f702a6358447e8cfa82af591cb0487ee8193000c00b800d019203dc0a9804f0f9e1c140ab8b2b1696596c1a585ed0436020c58241578006005c07b8153009e000c00b800d019203dc0ba81539ac62d7c67e831d09420784b2d40f78192003420180768193003400b8003021e03240a98003002e0034064810f009e1f0c90480fd01ee2cac3148b5c81ef013c3e1920900ee005c71f80f68193043c0644153891e57ccaf688fd1a0503266db8d6319fa006c6d4400d80ee005c00180c9001a55040ab816702a502ce19c821d04362f840598c4e82cf1a5c1868e390dba311c14e87150ac618f408d803d13c614247604157819201dc0069541002e000c09e8153957e2b0c553849d02a6586c0724153843a086c10a8a4514ba5594539413d80ee005c00186dd1352113c04d90c3150e024455e400d8192003408880770c9a005c00186dd053a26a4464400d819201dc00b8003157e28ac54388fd154e0034244867c801b2a1c47e8aa70dba00349318a72819301dc34b8017000658340648abf009e1f0c3e287cf241248343828ac5154e591c51580ed027a04542868a5d244229ca09ecac5150e006c55e40fd96ca591c6b440f7ac8e003464b40f19ace591c5b140e588925942064c10d2c1a000c00b8abf009e1f1490680c9158a28ac08a800d14ba120453940c9ac1a000c00b8abf009e1f149068077002e2b1406481151586047452e40bf821a2d7a03bc077002e2b1c0018db9017e35ac0848b67027a23947374077817e01dc00b800301ca061c00b80f102122a5a078c437093e0c9430c80f108b21f4a072cd631a6e) (ReplayFast.packedGroup 6 0x1a54022948f18064bbc079837b0b9614142f4838f03b607145be81751639076e18980eb043615d417b8695066a076c1108e91011608cc68295df0efe33d43cf87a50e3908ce91695b0838b08ccad8877f0f4a074404881c483a3374c3e88cb6808b08fc11682830626125c075821b0aea0bdc05986952bbe1dfc3a987a5008a08a42f8966507a60a8499080c104b60dec045950b024604d4a8880230356157c58e81c5196d011611682832bbe1e0c381877f0ec61d4c059823f0c6a086c2ba804516fa2cc41bc8af52a5e2c742ca85b2808b08b414195df0f061c0c3bf879f0ec61d4c3be80b3047e18d410d8575008a0794a9781d106f225ac67a41d1a41215d45fd8beb11be53f447b80a517ae01b63208f50808b08b4119822d0506577c3bf823f0f4a1df424b80eb05ee1a540228cc7196e1dd404883cf0389011611682832bbe1dfc3b187530aea0de411f80b30f021ca43d2863507f2125c075826504360bdc34a81ab03a2427c035806d140e374c5fd8091054e071423e83bd07ea01142f7867700460e549a6404581ce0bdc327890f046e130c3ff858302161a3421488e301c2011405286f2838b12442548487038a01c211bcf65046e471211fc22d05060c4c075821b0aea0bdc05986952bbe1df43bf92090ea608fc11485f105424f8c12d8335024654440d58cc7163a22b465d423f845a0a0caef877f0ec61d4c3be9205241215d417b80b3047e2df45b88b311fda128c1bc8b1d075e2bd211fc7ef047e0924683422d81661b6c74b822d0486255419f8715256e180c36d821b05ee1a5412b870d061a17c42ae84f10a12180c5698a9d159602d418c843106861df43c087670e5209cc07082210116199a12bc21b15162b4c3c78a9c84870d04088822d810a02ca0c8c31d1516090c56940b3832202cc56d80b3043615d42df80f18f061c0c0c040b3816604245bc857504360bdc0788e7d068a1e0c38193a116b103c60788191816608b2078c0b3039a086c2ba80f101660d2c3c187032742064456f8a31069a09464098ad281e302cc078822d9612042453140f1816603c40e6cadb02122de2078c21b0aea0bdc19c869506961dfc3c087530e521c04078830d045208b4518939d1c72204c05181a915a6073421d81231122481c070422d8aea086c1a587830e064e840c8c10916b103c60788a8b02122cc2078c21b06961e04380877f0aea03c49b4812f0fae180c0c88ad3149610eca3041918ec61d4c084837915e903c62ba821b06961e0c3818339045a086c1a587830e061e04394877f0ec61d4c17b80f115a628c421d939d014607ec07040f18aea04241bc88af163a2dc421d8064816703c4059819128dd061e6968fcf1b4102ce1a080f101660c7412893690b46180c0c38c67185a306c12b8c5f18920a4c22585411f420b4212bceeb057a511a0c3c251068203c4059831d05ee15d410d95df1dd61e0c38181870b46095c68782931bad095e2d193a119ea0a4c6cb425181e206446338c0b185a085405691fd0f021ca45318c5b0497111420280e083230d0407c8111063a577c3c0872901e206446a580ad03773a440458fd301c10646078831d2bbe15d43c1870304364e8418e95df0f021ca4748808b1a5a3f4c33140f181e20d04125819118ce31ac9de8c5f0b4a298a0c8c0f104960d0437580b3063a577c3be92090fde06ec2d28adf15161d7c0c841bb866a341c569830d045206ea125c3410dd6092c10d84551fa6465a125cc0b0fa231aa038cda100e2329a11fc23f197508ce63e8c1b1a260bdc03841bb81d618740c140f1863a03c49b4812f0fae180c0dd834b0efa48243f78c5f17de375c17b8543118a0b42078c6a7095e02cc18e80eb092e0c4c0788c671816306c10a822927260d2c0d48c5b0efa1e0422292090eae1ca43f78c5f0c7e0bac0a940f1863a15d410d95df0efa1e0c90487030fde03c4116c9a30b1616ca078c22d1bad02ce1a080f9046a02cc0d981108087010c36a40b3846602cc18e82f5068e1e0c381877d0ece4da43018889185a352c2ba821b274234b2059c2350682039c11982b3063a0bd41a3877d241203c410d824b1e3a330c0598d4a81e3302c10a80f0849708cc10d824a81e3302c61692b3015a03c2125c31d05ea0d1c3c187030efa482407385752742329c69692b308c602ca119c341046a08cc0d986a68493376c5698c5f094e1afca7e94b90aea180c051858b06f254fc5f74243896e1fba119c23305ea0c7409787d7068e23f43bf8bef15a6317c3a987630aea0de2119c233046a0d0412181b314f1090e11a80f9068206cc0b08ade847f01c46ed4233863a08cc6058cc30aea086caef87830e064e846534233863a08cc63387110efa1e0c90487030fde375c4d1858b13a508ce25782f5063a0d1c3c187030466268c31f858b047208fa119c8fd18be15d4119423f93a6316a11cc215044d08ce18e82f5068e1e0c38188fd042a08b69d08d96844f0c74ad887810e521dfc3b1877d0eae0244222888501c20b3411081f98146054a0f8c1251775078618f95ca83971aa49ed41919f4206ec18f83450f061c0c1b581908377087410d8b9283671bac1ee4191949608740c3cadb03034e8455c41758b2a08548d0416794f205867d0872d094e28c2082c6db0209039636d80e482af06a4a9892d88283))))) (q (q (q (ReplayFast.packedGroup 6 0x506a066c00f001a02140668a8b007e2b7ca9a809b03f60d64525821921590356370803e819b003c042803f06b22a2c04d81fb2b6642b2042c10f001d019665d93bd1985003e006800516a2003c0328d21155a01d66c18fcf0e661e943cf8497038a159c6b78d5b014a3592036d3311b0501960078005001a2d440888229061a00146c180eb092e019419a861d00da35dc06086eb030501b69de806d1afd019624b81c50ace00146c184a71c2a3272007c005001a360c5a88ce9001e3484008c4a71ade356c2218a04801f00140068d8316a2003c088800519d2360c0d980051ade024431a8011193a54bc5e48219024a356c4a5854500c61cac3a7819280bf252c2a294b50e55004617d832b041e06aca5d8595104e20ac7a487530ec61d6c05181f502924d74153805f1791003e5a88ce91aee02bc253832b1ade10b40488538801b00140068c3d021e298a006c011021e28c40328011001e01d419986dd09561b5430194b30b16043c186812124c613b43578101153a29e452580ad001901d6008800f00ca0ccc36e89f300e901fe21d88c480eb0ccc36e830d095e529c09086d50b2e1abc73485828023003c032800516a201d464e8005155a0014690940d1afe00446bb85a3052501d60028b51001e01940028d2113223594556940d1afe35bc748808b00e7111424880ad064614e4070808508be1c9439386070c1e482406887a501f60fc4039807500fe0b8a042c445092202b4191853901c2117c39287270e5e48243b380d10f4a203c07d827301aa0fc4a70807300ea08940a782e2802310546b7400f80ca003c14e801c801f001455684af000a01943268d7f16a208a419c830d01d6125c6b784450022168c9b4812f0fae187400782c1179235dc22785f50a8602bca85935521f500463268d7f1ade1114186849701d64e4c11483390d2a32741078085134618fc0c485970b3a045448781bf0216142400883bf04b60a7c5e48171127a10340be408596a2327419381a9095e0ce46bb87ef0a3a1cdc301875b0db2054c2cb88b52a360332032c00500ca26dc61e4065800a073c00281db00ca043c69080ad027e1a7404281d31afe497c48192ef291e300c067965d06f64c5487a41d39a420bec70d8d7709560cf4111832301ce168c9b4822f040a180c3b581a90e96118c3914085800a043c6908d650aea327410780851afe074c3b182bf1add01960028065027f04fc67441db96a2043c5184065800a01940ed8aad060e1b74aa3942929d1076e002869d021e076c6bf925f25de4c320edc10f1aca078410c81da83c315d408781d30aea043c3a9876306f2076e0978bc880cb01940e7c9b71559019617d810f1322359464e8575041e06ac0428d7f00ca35dc4d1858b1ade073c3ab87e913a5073e248863f193a12bc0e781d38fd64e846ad41cf8bb6024422283270ec61e9412083f30442117c0a980a30a710196193857505f61fbc21d87330e6e1cd43a987630e061ca41bc8064816715240114005800a02cc56041c5861a59943ee418f894e553a0c6c6b124b6141408f40b3800a02cc628405f86f2049402f40b3800a02cc0848b60816702cc0028dbf063e0bdc24b8341094e1944a7c872d0efa1e0469c8caf2412481439487ef29fa2adca5c8db30146180c2c585a52a7e01b46c58be31b5618c467f40b3800a04245b080b31a7239f410d82f7068602146dd80ad0f021ca41258daa82cf07e407040b382120bdc0028b61016632bc77587d71b6502ce18e833904360bdc24b81ab095e02146dd8eeb0fc636cc3be877f0f024ad44d1863f0eae1d4c394858b0b2e16740fa81491b5611141138cff045224f413a88830761017e3f08244800b0014531800500be31ac0598c2d02ce0c7ca7c80ad1f9e1f4415e8f490e6a302c2c581618ed63e9413740b3800a017c63580b302c2059e0848b0882c30c7c24b84a70fa2302c0368c1b05ea23f4b2d870718be1e0405186350e52074c62d8c490c622e4a036c2290be20a843af950a80bf02cc36d940d0212300c9778c1b1612316c2e5803701220c74248851918bd001605982f70aea086c11680052aa6017c0368adf153a0d140f0877d0efe1e0c3c08ad30f3e1c0c39486cd14f224740518acb020e2a2c9908491123a028c19d84b11572110c2b785b30b6e03841db858b0a8a022c1e483d71496192c0d19278820f229c2218ab880db0bdc56f8a3129f22a7202fc109045a0014aa9857505ee577c3be877f241248143cf87a500da017c5b48b59014b12447a884430ade119c21f406daaa62df46a78e6108c2115c6e9856f1b41017ea5d805e80d719ac3368bec80bf15d47e794fd11ee25940528d4100da061a022c77d08c6579a002c005066e011411680b30d2a0584409805f061a08a42f882a1088e1ad44b6846b020d017e10d857505ee219456f8a8b15a60c7cad884a31eaa1df43bf87830b1616342c892050ea61d8c3a786bf075e184c5258479039e0494047808d00d654440d48209029206340c7805f0a7e1be20b0c2f701e729e456f872d09460942002c045045a02cc141800504520a8456f8a3102ce577c19a94fa800b0a0c10d857505ee28c4aef886515be2a2c0c8877f094e059c0b086350ea61d8c383952f2a4602945258479039e023c0024045821208fc1168283092e03ac10d82f70166) (ReplayFast.packedGroup 6 0x141888497007606340758005067208a4748887906223cd400481b70126007c00881d50afa0f8424b82350382054c257844f00ee02dc3cb909320ee474c8968067006213ec76c812a8023125c487827504a618f40b592d88017002c08680d500160014016806d002233646878b310b72344c36e83e91a0e105468240118016043c036801100b501b6038802d80160354016405b80b62b7a016c02d001600440368cd91a2604340908b3080db00b4005810f00da043402d406d8022506c005405b82022a72016c00b021a00b2017cadb14f22b7c525943915a500b6008800b065a00140178c7d1a1e344c59893bd0b2a341c7a494b9014620a441587010e0633d42258541005a2eb4151805b0c06197202dc31129d60a5414b839500b608c409d402f8016043c008802e808f001c04b402f95b62b0453c8a3115be129c6fb88270f4a2ae428a8aca802326dc005c02f008e33a40088005036a01c469080791b060444978833b1aee002c0ff4011800a04240418b511a4201b408280111b0501b600280831a4204245a8947500d9011e0238a8b008e00140178071153a06d4088833b03fe05249a988a280e324140024047805e011c00281051d2206d443680390822051408480831cfa0c4491c8071010e2cc468980ad1f9e3d24a7c87350b160af40b04087800a06d443681231d22022c17a8223047a1d8ca8e4085833e080a038c1051cfa06d466c8b411a9e0bd429b834711fa05743be8d43114255ac18a8086808f001401781b510da048c08480831cfa3a44045804700f223a42e5807101c22cc203cd4750009011e075831119b20bd41a380710efe172c3b188e9047a0884437402f808e00bc64e8d65155a3484002810916a202b403c88b3102e360a03ccd7f1a423a44045810916a22644039c0731add00be023802f19fe336463e8a8b128a00140848e911662022c3e88d131166343c0398d04805f00bc0428047014a001407281270d22193c17a8e7314f2596c3968595042a1df43bf878108ca48143ab876302321ca435e8a9d1582099c30a861701a206c40fd822305ea1a74428823d09f213243dc87210ff2178c08380b104da01e40fb40a5a7560216023802f000a125c17a88ab014a02ac3e880848157331ca7c8c8c814b03e40934085800a125c45580a480cb04fc462402f808e00bc53c82b3013608540fd90ac805f0bd40238e7302123a44045802f16f22c745a08215044608cc2ed8b68805f0014748808b008e39cc017890f0b9601c409181dc805f001402381091d2223349378065056623f40428005008e042474888cd24de133404e86eb005e331a04ec4a90afa0cc422a94eb08420e544a840859d7e113c46290ec80e30bd40558346808f01c40428071008e027407cc31f02123a445b08b310116596c3bf879f0f4a2da4079c08116b101c602380f900e20444069cd65193a3a4404594bb104e1e7c3d28d6f0102356a038c04701f20444748808b06561adc3e88caf18fa0bd4b2d877f0f3e1e9403881d0813b29e435b821506961df49028fed013a2cc44098d06813b0bd40798a3080cb01943e88a7880cb1adc375869501d6125c3e88c7d00ca558c25485fd0efa2e742058774808f027408f80471b0655045a84047800a0c44093954112b6034c5b48b6116622c745b885cb0922085418d95a9008e1eb2093cb7d02122b7a08fc09d023e3a5c6c1411f9d2e2b7c052c31d1a260bd4663821506861dfc3d2879f1b7e3a440458dd300e301c4040c0a50886020204ec11f1b06327404e8085810a2d4204ec327155a12bc6bf800506221a5424b8e91031a022c26695eb013a35da08fc11f039a047c0938167102628c20b3ca8b089e026c0fd8ad314f210ec10a90ae824f04247488b7d16622c7404584af042a0bd418d8b69069611142ed877d0f0208cc1a887570e520b34110860302cd047e0028695063a047c6f08d0f198612bc10a95b10efa48243f78dd7256a268c2cb8adb092e3a4404ec1270072027497c83d5129d049e18881dd03b215f41728152823f049c254811f15962b7c53c81811515047e09384a9023e36fc67f8caf1b56060610a863f044d047e748808b092e049c254831d000a1a54266811f024600e404e92f9129e0f546898dd305ea596c2ed80aa823f0c74002831103ba07642be82e502a6047c6898dd305ea0fbc1b8807082a71bac354863f125607ca093c153024e06420a9ce91011620ec6ed8cbb1a0e12bc10a88c51b8e176c21e8238829f2d046468bbb0b2a084c2a183ea818b3e7410980c4827f10ec781410b904e1ccc42f4101ab4e28c2070cd0f0b72344a066c217041a2e82006c29d045258942a793110a52235a002c00d021a0034002808582122ab2007d177282e4442006c00d14c600140878c3c801b00340428a30801b003c085800d065e033437089f2801b042c006800f019a0aac4cb891306f64c1456f8a79041e16548bd40cd801e0334070810f020104867e78739105a16e4a5d8cc282170384066800f021e00fc370810195b616e454e40cd801e0c1c0668229053a040408786e501c254d40e5810a822b2b6c5658a4b088a52da085ca4b158208642ba91788203003c06680e1021e0cb4114829d0216040456d410b860e224c1614101853a08a41968f450fd229e41078ac10aea0602070c00f001a)) (q (ReplayFast.packedGroup 6 0x14e11480f50002096a028d02b00a21e2c3788656809f18740f1404ba612258cae3919a8083589475c403b8efa154a01ad211228100ce2ca87e480630a843178130805f039c056880501f607ac0f48768805b1a3c17d81ab064e50bc44b402383460802007c00f222214eca0a9148803b0bf43479596802f088c0a58e3501765202008cc691c2e316a005c3390c5e55cc0f34009851a471a002c0050622002c00480ed002206d4200833b1cd6137a008c009021a008c00280090212002c00b817b0022007454e805b14f2292c0a5902f2282528c9634023802200140058009002e05ec084801d267205b454e805b14f2292c0a59140803b005c0088005001600240bd805b021229e454e8a4b029600740118383251a15f40ee4023800a002c0088017001205ec2f8805b02121b6c53c8a4b153a052c00e8235004600b4017926102de530c296816d00ae0ad40188685137240a46cb84311b1d00c68be917121b642b48b9870f22fd00be3279133227a44d485386850d0619b41f69137227244fc6e983a70c2a029a016c099049e004c9b14023800a0c440058011002e00240bd85f100b6042453c8a4b153a052c00e802324d20982011d2b90132004c115816d04b644f489a90d30d0a19b405a913707be0f9c6e3401d800e04dc0b691330d064d5a00bc01700220024084805b005a0adc0178a9d003a008c8a784ad24c2530c0b68057084e001c81f93cb0c8500be0058005267e00244b9844f00ca45d2016c0110016005c002933f00120424076831104520cdc79a804b102600ba011c6472a26113c03291b6802f0044004810900b61bac00b82b71dba44cc00ecf0b1539005e002800b0dd6002425a81dd000a1bac2b3823b001239342c5801100b604245568a4b15b60d2c2a1948b0f050046002800b025a00442f882ad1309004600280090212002c53c8adb09e6159c0048109155a0854078834a8013002c00286950012056c0028009021e004400580170062007433d841f055627cc09b80cf1d7e0b747368099002605b486d90d520fa401c0f592a8803b002c0088009002e00740028031021e008a00ec00500624cfc188801d06660e340169211249e091c227803300ca05f457a8bf717d610545f74033889e352c5dd807f02f900c618882a909c20d6a00bc0050012043c008800b002e1b8436e80238062008c58e8b7d16f2031457a40319a96053c6a7401785522342004c0050016002400b81b50222125c601922f0ff5005e0888005001206d4008800b0622125c748803b059248e49178edf26ce093c2b380170dd600cc5a88b6116fa2bd45b48691043a154c78c907300d61e0c018917f0e061ae42d94033800a002c7488edf002e1bac07581b50592095418b824f062248e424b9367082200cc03a8d2080673a4476f80170af6159c04581b5245e00ec01980ad0082010c92284a729f2037c7e78539057a1cd4214876b04de09cc0bf860317d62fbc10f868d088600d44504043843a2fea020ce911dbe005c496818f0bfe05a2019c0e71a7235046a78bbb0d22129c10e803120e50026008800b000a002401985f10086300c07280408087002401980110db6010c020ca3100b601040278c9d1b0622f45e4404f925a129c56f404380660024005805b0be20044748890f0116159c0278af500862da2027ce910116002c36d804100ea0d2c496877d0efe129c904879f0f4a36fc6e98081030d01066908c8d0fa2353a01ec2df03720e2a019c0330012004415b805b230100ce08886eb1d22022c004805b00662d445b08b6906961dfc3cf87a501e500ce004805b000a3a44045800b002200cc1a587810e5206ec05182c51d7d00ce4c88d65193a35fc0398d208013002c00284bb0011008e56d85b915bd0026002800b0022008c088812d1d220024a478c03012621b42bd883f007a00cc029402380460442019c16328d9008e7e9804f00160014279812d10da06e446880111d2220fc474803301260024029857d05be00ec02f80410342498402b81630046044c22790cd201241ac81590ff09f2223a027c00b000a13cc096886d037223440088e91107e23a4049800900a60b7c01d804f00bf12bc4df4033814600ca027c041000a002c0968177002207040d0926100ae0ad401990dd200a1cfc8644033800a004404e8ebe80230014005890500220a74add83110dca00cc006801d009e2c745bc944915e9013e00580050dca241414e95bb00660c44196810f0452013c2e58adf022a3d14403404f853a08a470795052572026470288fb00264e8a019c229009e513405487bc8023002c11480050622004444585f105420f4ca828f3100661c34601896d013215ec00980a10d1623e414b40338066044202dc0fd00b500ce002800b002217c4487856707a6022c445803316a22bd45b480fd0087017c5ac4033800a002c11482a11e6217c4487857b0142159c01d864d1116193c1328235038200cc0698d8280671a7407e917f296241cc8b8834b0b7613dc019877d0bca48243f987f72c8e1ff438b806f0986019ca914031892252c48b8834b078a0f8c2344011802200c4021811080b732741098bc88087002c11a800503823a441f088e90076094c9fc91ab20ea449c01988c30e821c5c0378067211900c6375801180220442016c47308f6010c17040118016) (q (ReplayFast.packedGroup 6 0xd5c002810f0002013c2c2805902b2044c082814384a245e48dd818b207104160898585024e505c1289121024a053a02cc33503fe014e0fe92d8809f0cd40da82d910810096128829a80031204180829d021e1b94000805911ae182c01281fd00a64fe4a0780398bee044a012c05911ae05940868001105e23ec00286e5053a0cd4a7386390c4e1b8c01c8025009d0166372810f09020164147816b029d014e0ac81650452096c40c805280b30004002810d0dca0a741148301066a4bfc0a186c503c64ddc97e825b00b207fc2b186e30cd619a4050850f0209078e36280050c6a1b8a0a1c10d000200143729493133a4bf2000c3010dca08a40008935053a001410c400186020a74114825d0002001408686e509020cd446b88fb0c1605940a1802509a2187432281e303fa18e4371416b84520a7455a816b047d08661148efc82d7043408781bf021e05ac36f813f0d1248340e7c573057d05ae14e8229156a00142408335001a1b8c2898249039e05ac10c93488493001418080af0492040410c85731d56438c30e94f6849310ec22790ec847f23ec002810d02a603cc10c824901be1b7c289823f001a07342a180af21c1092630186b706562adc371882d0c6a1ce43f781cc807702ac12481cd05ca03cc18e87ef241200ea124c24900c603c2124c2e701e602ac18382410fa2037c10e817706961e043948249256a0b8c0c381e90122252c0784249843a05dc1248983202d0c1e05582e701e6087446780df0dd2129c1a5892d0efa085c79e830584a216148ce42fb8a3e4df217bd11d2196036c80742f3a35a43ac06d90328523062405581f30522087a178c2f101ea0ca407642f1863e0c6c06942ef9c2e558410242eb852208b2117c22f03e1040e081914081d30bdc074834680330c2400c81dc83b30c2472a8137003300640ec42e7800a0bac173810901f60c6c14142e9853e1562173c10905d204fc17382eb05de042418f812b018e131c410821d0e0a044c705956504590bbe084814f05d6042417482e7027e0c7c752946485d70424086814485d30424173810d000a38fca3a814504a23a94ad788210e0a382c11642e7800a0b96084823885c71bb437484af00610b8625395e884c30e0ca108260836f092c07a8327036101a60db80690782266216ad02322ea0e8c1d483ad22e645c46f7917685170a2c10e821902f50b36166817b042a091a168c0ab042a0902166c20f043603d2165c6e900b64682162c10902750b0e21d8910858300140c04045815a0d2c022968c857f0bfc75286a4857b047c3aa8126831f061c42d818e809f0cbc1808229009e096a15dc50504b50a6e87890b901ae40e214cd00721da0374850400185d2000412c422f848208bc1488078852706042ea816c851b0014376428b82b6086c0b1428580b6460209ac1350c01041602881a522920412141c239025603ec752835e848703cc0d8824303763a942b88003069109f600280f5043e02ac0d181f30342052c2b883710a8a4554477915680131bb4004427781ea052c10f42758ae203f2139c2d524d109c6324800380063b9a0fdc00303f5016e001805a8087000c02140cd80060332002c003000909b6001828c84cf000c75f403f800600fa12bc0030505095600195ce84a7000cad0425180065652125c0031cf909260018f70848f000c605424380062c72120c003198908fe0018dde8477000c6de423980062b7211bc0031b7508ce0018dc6845f000c646422d80062a72115c00319b1089e0018d38844b000c696421f8006348210bc0031a9908260018d8e840b000c6d541f980062da20fbc0031a8107ce0018d6e83e3000c65b41e9800637420f3c0031ba507860018c5e83b7000c6cb41d580062b4a0e9c0031b6507460018d76839f000c6eb41cd800637620e5c0031bb507160018b58837f000c51841bb80062d820d9c003166106c60018b508347000c6b241a18006356a0cfc0031afd064e0018c1a8323000c67f418f800634120c6c0031a0d06260018ce8830f000c6884183800630b20c0c00318d105fe0018b0882fb000c628417b800630f20b6c00318cd05ae0018bee82d3000c5d6416780062e820b1c003172505860018af482bb000c5dd415b80062f220a9c00317f1053e0018a62828b000c556413f80062b7a09dc003157104c600188648257000c560412780062a2a090c0031595047e0018ada8233000c5fd411580062faa089c0031495041e0018be2820b000c5eb410180062fda07ec003195d03ee0018a7881f3000c65d40f580063272079c00316f503c60018d9e81db000c6c140e580062df2070c0031b7d037e0018de281ab000c6f040d38006331a068c00318d503160018da0817f000c6c540bb8006367205bc00319e902d6253831d015a53e495982bd290102c60da9589247102ae0018d80813f140c04f40a985a64ee2053cf910b6102960018d132a72378a008c0030022306a004c0030b12002204ed5611211026600181f1185901c618e807080df039c03740978b1622da00bc327002d021eae985990715020e19a94c6801b0c040064081899e02fa03fd5f51fa501e60018c7c80ef124c70f40758a0a17e2039c2fb024a526a038c31b164101be11193df1c6901b619c829a80d70444033c335036a03ac2cf4065a416194202fc3d10405) (ReplayFast.packedGroup 6 0x193cb2d824d0efe12243b1920d059e0094045816682df0c7417381ba82d301dc1024167aafe09120abc0050475040608081190b7205720a5c121037e4dc40ea414583c20b0473d817e827b040c2b9817b03c23bac0bf413985fe053a027c3a9009d048e2a2804e81e30eac02740ef86e6013a066c439009d02ce1d2804e81530e8c027409f8742013a04cc39f009d024e1ce804e81230e6c0274081875a013a037c32300dd01c636f80f0809b003c3294047809a0bea022c52d013d00de26e8080805f0c84017402d81ce00b2009c013008d003ea6682e710fa0444002809310fa0b440558037030e0bd41738071048203cc007862d0d2e0c3c01d81e9008a0244a9482170efa0ce44d182a70eae162c0ab90ad124a03ba049c093006e01041738093000600dc10a850d098e1dfc0c8920d05dd024e01b887d031207cc2f08df1103620743d387a1034615c438e804e80230014148400f802221f417381b1059a03d40bd8005015615cc0738327035600dc0c4801d0eb2003c148887d006e062400280ab0c5a0ce44d182a70b1622dcab481f2802321f400882c1059a0262008c00f05ce000c01b8005261e024c054820d002102a60d5820d05ce001401b862d01e6061c07380452a52085c3be877f0672268c15387570b163c7445b86f68127001412080370081003e1738005006e21f400789a30b1600ec02d8103012602640d880f502f606241938573293237c40f94099806e0104008c2e7000621f408183450efe483400280370022063c0c94011800a00dc008409382d2056c0b3845d02c5004622e8010808305e403c400f806e21f415880050082016c0078123013208bc76a814b28b605bc7ba917b120e169c753404182d2056c0b0815d02ce011406682470422058a01bc03705420ab4990887d0c5a0104002803b05f20b9c12583470efe483406381bb05ce092c002803b05f20d1c3bf920d095602ccad785670126077405481390279024e3bf920d000a024a059c2f908ae124c38380ad03ed024e063825110fe0812020c87d028a21f40f98005015600dc15684ab0c5a068c2b88041040e1b6433c8685034200dc156887d02b60a8499094cd13060d7413b913b227a44dc283936c8083001443e80ab034615c41858037055a056c15082dd067a016c13b8983228244ec33c898f04c209f201bc037095621f431694cd00821b6416e82d304b2024c166812d00b5024e31680410aae12ac36c82d3006e0b7449c92f48083533401b932110fa01040498284808300dc99080410127192c1ae404185ce533401b9321095621f4018835d04be3c84020804e807700ec0a94037a99a00da034c005119d010600281a122ee15140ad816102a605744918162806f00dc43e80690d0219d402786f50082261c02d82d480831a04002858504a20102034c04f000a21f437a8069059a1614128918723320eac816406990fa001417380b3012a024c18586f5009e01a476f801f1e620e5c4c4812d00b60ad2059c243028a0c74141404190fa0b3499084ab0c5a19d40d286d905ba0b4c16f96250082159405941a587a2069201bd3210c5a00dc10382dd05a60d74b128e9881b30a6448080d901b6400a0d2d187231a0e6c8c941a1800a1ba402d9475051506761738110830b033c13390e08277033c13390e281e3000498682ed083223ca04dc09b0b1209b40c290ba80ff01fc22a8589013609b40c290c080c7018c027405180a2013a062c371009d02fe39880fe80430c2c010404f809e04ea05dc0cf08a61e5c880404f809e043c0d040b7863e3cf43d8404f800a03c417c82c5038a069410480bf033a0314162800501e20d0400d80b701760a84027813a8177071418e95c1017502fe112800501e20be405f8fb6834b3bac0ed419d800a03c418f82f9068e02fe3bf920d018e02fa0c2c1fb024d05ae0b580f502f3006c0f8416b821e03ea0b2c3591da9050e13a8240826b1b7c01f412f845a052c07d410385f20bfc0bd4099813208aa03ec04d0e8a0bea02ec32301ce1dc40d4952c80a70cf40ca8022809f0c2c075822906724e4c95a863f13464b6437682950a66014c2b1805702e217cc09a825a8097069ca38819c8073150c32c402585fa4af435285d7092a08da000c10f000206d416c8303009e0cbc0ff82db050d0006097811300720a9402787db000246048de818b207d0006000804f025e00e415287db22920a3c2fb80052942507c012403980720004002807c807304bc081804f000218bc01c810f009623ac02e8112809700e4027828104f6043c09780010502012c089405d857a053a01cc04f0d8e1b14317812f02060004197810f06ae0d6402e947706b2043c0028113007252840a14039821e00e202ec00511824a1c28184fd2472044c753816500ba175c0e1814e82cb15cc0b6412f82ca04bc0b5416585460cbc0b2835a82d70a8c0ac8005009e1b8c33481a482cb0b5c3a14103800a043c11c404f8002013c041c359007d012e025941700f7040c958817900f501f6371803e809f043c0008127000a04340278083030a0cd408780010472044c0df8165027e1a5c44689a30db20ff41ab81d508f60af408f80af029e150c2eb81b500fa1a6487781c921e50596087810d037e001411c82c7102a04166f88120809f013c000803e80b305fc7a480d0809f)))) (q (q (ReplayFast.packedGroup 6 0x4002025c54b0092140427e91d9000a01ca024c359051900ae002802b0a96022a015c4cf0a9613f4280850300ea012c024817700ba47448259129005613d439e874506de423a024c19902ee455c80d910b005613d439e92c122ba06648a8901b0152454c02485a922b201548ad852107260fe494c404b811a012a02ad2ed0d8a035a025c0550132013c03a81990a0613f42a584cf02ee012c8af912b00521cf43a284e923be478c84881510d26099429192ed23c1015603a81990a0613f42a584cf02ee0154808901d20a201f4014408d8a96115202ac1990a960244046805508aa407a046c5030a961cf404684552025023603a84fd0a9605dc014845520b901560bb80750122152c3a285250d264b0402a83f908a23ff203ec73d0e8a16a48298ffb02a21a4c132852320ae4bb482c405580aa396203ac07d0332140427e835900e901f60cc850109fa152c146807581e20f4400280dc80e3152c03882a909fa001411a80ef0332140c28084eb02ee1bb4039913100ba45b409483d10e7a426403e91f880e7269412840718a9601c400289a503320f44101808b007e009a038c00500e215d42b880c5134a3172038c50109fa152c002808b00b9012e025905101224172037c49303f10146028924900de01c404f80b320b901c6828808123b901be83091eb0152479202ed06723d202648ec404b809e02648ee4039821e00143749181004e0f8402d403580820902013c2510b0a0b348ce401d82fe39ec0f0401784824edc0e6400d85ce0444006822d000a08e400b814f003a03ec17381bf0072047c05685b9027e00d43b39369004e534201cc01d01f60b9c0df800d045a00e4093832f000a08e400b8139029e27cc36f813f018620540e74039803a03ec17381bf009654ac09f84a70071012e006822d0446007407d82e7037e0cbc0028239002e04e40a7868f023e01740254039801a08b4111801d01f60b9c0df832304aa0cbc0028239002e04e40a7868f026202b43a592b300ba1ccc39a87390ec21bdc3b5882d035206bc0d6826f0292148c10080390b16044ca5c82af027e1b7c00780cf21e900e6111812500e6053411e85df011e023437e401d801a08b400e8127002e053c0d58005047204e43478039023e043412a942d009720544584039803a049c0028239002e04e40a7868f001a08b401c810d037d00e611181ab0642039c037959f03aa1ccc0078fcf027d0076006810d037e007408f803913e61b7c09f816f102d00e6199813f05ba007408f82ab021a06fc1808017029e06ac002823902720034116826902f1007608681bf002e053c0d58005047204e4006822d003a0ccc09f8269006b20549ea8120803b005c0a78005047200742b9820f0b0a45e200ec10d037e079400b814f001a08b4154811302ce16e4097820b027e00d493b827f02c9005e086800d045a005c08f81bf0b7204fc00e947501f500760068167037e08b400b811f000a08e4347801d024e088c17e90a5102a3a943e0401d802e047c006822d037e16e409f80390552007201cc1e5066600341168017023e044c0978543042600d4454942b02c9007600b800d03ca047c1168157003a044a013c6031cf100760968e190df6012a00bc303001a04340df8167002e1fb415580fb102e04fc1998da2802f003408681bf045a007407d8017027e3f3c39c882d2975005e00e80fb024e00341168531001e043408981d5002e06fa00ec01d026a04fa00ec00d045a0b9c0df832302ce0cbc09382231f9e1cd43b5933504dd0036002800d000203ea006c10d047206fc196801d0226084c013814f027201d409383010dca08a414e800d02f21b7c7a2813e804f043411c801d0226084c0df832d025615c40138097024e0bf4ab082e11036207409f87010e0601c4257811f0bae150c0538038812f0c0c086801d0226084c0df832d04520a7479a800d023a3cc409f80a10b2a19547a4400d853a044c08f800d269101d600e811304720bf403a8071023e53d40904075821a08e404b81be803b043411c81bf00ea049c00e8097827e52ec413920d0209007603a82a3003a053c18195470dbe026a03ac01d029e0c0caa3832d021a06fc15182290f7a025c36f82e9064e03dc25780750d8a16749ee882f0c4e4f840994097827e1b8c2ca8f490cc2195203ac11f037e268c36c81d50c0602bc21d814a803b0a8c08681bf064e08e43478255065a0bfc10781ab003a049c180822902f248243ab8f450ee21fbc09f81d50c7e025c4d1401d8356083c11c8573038206fc1938255046a00748bc88270f7652ec09f8135023e01d429a41798ae61d4440a88971efa1a820b6c18302da16e4068416f85ce059a0b4c0f3015a085a0b3c22d015a06fa065cfb30195055e0bb854304263e2a084c127000a0484175823881e346248c78099205d00960d18025046d017e9b0805e81bb080c8ce88730285019e0339117201a0374027911281bb03c488c900d00ce445c280838501b903c680680670102445a06ec0dd2145022e1ac86ec80cf019c88c900d016603c488a91130116432494084cb06fd022e0339119201a03c488986f50115035e15186ea8117035c851406788aa1a0488d402582ae009411383192b820812012c15702fa04ac0b78169004a019c1f080fd0422041a012c109037605bc0c885d705f2) (q (ReplayFast.packedGroup 6 0xf6005852d11de01f201bc55500521532019c00b0a5a016c2a8850101e1008e14682b72301002e002802b007a008c0058033006e505c678808e806f00dc015800b00660a2c002803b004600f4173807b013e058c0b0815b233a1f7c341866928d100de01980050b0900ce005802b05ce0444011803d134a00dc02d803319e23cb4341868100ea4bd426d886c8067002c015803700b60b9c002803b0dd200cc8ce8571012e03840d187d1037500ce178805b000a00ec29d85670a4e0b2c01980430c92165424981f080670b9c07a81b1006603b201bc02b05ce0444302803c801700f401b9565006e00ac1738111061e00f40118029054e01d40ef946d000a002c37485270082029407a404181320014374804102ea010a01bc03d004624bc153802b05ce001401b804f009a18bc678829709a2051a027c0050dd2009a01bc03d004600a401b8084804700ac1468005009e008c013401d800a0072011c04f007a00ac0028023009a0174029801d830200740bd405d851a0b9c002803b01260a2c09e919c80a700ac002803d0046013419a804f051a14ec014805300ba09e42cc8195053e046c118806d0daa028c24d805f015606240cf82c303a1017e14682e7000a086c046919d027a03ca02ec335040206f41b64023807a0cd4027802b0a76001402e80290122017c48392470f76008a02fc0990ae60a3402f906702aa02642b982e7036206240cf80ed00f222c419584a701b602fa048c09902060b9c068817b0a6e05fa02fc2e7053e038c8e09181014616a42b9805880bb00ac02f804f807a2694027833524825594968404f80560b9c088803d009e0f842aa404f8056001401e80bb009a0264173805d012208540d88189033e03b4024810b241a013a05dc02b05ce044401e8005010e0174048821500a9024601582e702220c3c146800523020ae40cd88d4810f0a341f0805b0f2e576a01ec02b05ce030c146803d04ce02ea01ec02b01860b9c088828d010e00440028027061e269401e886d03be0014048938d025a066c052805c818700ac008800f010e0b9c13380cf016a030c062c0c50d061a1c88040c5a1ea1a0487640c3885a033410a80f8816b0b9c067826701161a0c86d40878056004400680b5010e030427e805281830b9c008800f019e099c0028251017b441434190f0816b001403e838708224e32043c28d002202d40438029056e0a2c8c040b5851a00441738267019e022c87a828b0052066c02990d1220a04f40e382c08167043c08440ad810e099a053c6830519021e19e808680a7001448387bb00a502968e1918103da453a04fc00502a615c4083407b80f61a0c429885c812f00140a14093800a4ca2048c005131e4e52039c2e700e50156002805503a101e62eb942725790076173801c80ef0b9c0dd8eeb03a501ce0d9801b03f1010e03c807702320b9c072809905f2004400280430aa60674775877f039601cc048407980ee046404c809301a6084403c40778132004403b80d30126085403cc4c701c101de049956501a2519424981e680e7024c06080d500ee079a031c2e702fe045c0c14011802201cc02fc005011d004600280970dd201cc173819d01d6017c8c0805b043a0b24208821f0362029c0088137015a43d40679321010a4d84476838300f1017e00282b100c60b24208935f049e4e34167805f08dd018e02d8063205d025e039809905ce05840ae815b12360462045c2e704ce0322039c0730132025c04f808b030603a4113408b813e025c04c82e7011605fc0dd8495124d022e04c810305ce53e404580b4813f026404b810305ce087c05281a2812f027c04b800500220ab40968309051102960458e30813f026417382f9014a06ec11394f901c1025e04b809f0382029c0528024813f01cc04c82e70206027c1a2877f241a02cc05a94f902fe52340dd40b581a2523407040b38306523411340a785ce029a04bc2e7012e070401280a5014f087c0cf80ed0b7206c2052c0730132028617c9233018d025e173809f0436025a04fc09905ce087c0cf80ed0362068c05e817a81330b9c00280ab01e6037c04c81870092027ca7c8216813f001404c80df000a061c02482e701e6129c055872d006a144401d4099800a037c17380f3094e02ac04c803b033a0f843af82c106ca090204cc00501be001410b82e701e6129c0558169125a02d47a482d1029252ba039c2e700e5025e0b6817e81270b9c12b4091a41a0292047c6e905160c12046c31d00ca03fa017c223005d022e4108705102a48247db80ed1f9e06c203ec2e726be044203cd1bd2356024c8d840758372028496c407384a6095c0d84071822a0314083405d848205ac03c405583e6062431480aa809f50ec0f9404b8dbe016a024c2f505fa02aa014c0490052140427e91ab2382460481f809923620f442d491c28093152c023c28d0057043c0064029805201540158075033213f41e8804703de07ac8b54047805606641e88203009601c407e4029a7d2152c024804f00aa012c01580750332140c0bb9021202a00a439e8745008e0f44834404f80ea012c027802b0b520f448f840558096152c02a804f00ba012484b405d8a9600ac02e805500ea06649a8850309d601242299081210a41fc20981c703ae427202ec4fd0092426202ac02b00ea13f47ff83d10b52) (ReplayFast.packedGroup 5 0xc173800524c64da42c280472a56003c31782630cd610b413390fc802700340878015000a004a00ac015000600ac16680f5009e000c17381b1001e12bc0d5832701ce0014055857302061a3c2c281a3027638c419c862f028220542c587570ee252640fa822102b60524ac54015800600ac0bd4003800a0d0400a800300270a34013400385ce00540018013001e007400b802904ce1f7c016401785ce00140798065002d00a6009800f003a0b9c00a8003005200b6173806f28c900a62b9800f0ca21f7c3be877f014602bc3a9920d118e03e4965802d031900761738144802b004c00283411c7e0b9c002801d0052099c00a87df011a12940e64015802a00a4173801d000a03cc2b98585027500a6009834100d10076009834105ce00140c0817f02063bac00e401580260d041738005059a086c0c0817f0206005403184a5003b233c0f0401584360d040098005009a0072009c3410022004c14582cd043605640484013800a0d043748304801716ac3654007800e00a400980b2800f00a400580070332001400480130022002c003819905ce003c1cc8267019e005487540298026001401580330052161406040298016001c0cb82e70026066401581110616032c019801100520a348c090f5015a0b32019c00b0612001c0cb800511a9005680380a90189004e003800b02b200ac00982cd002a06648c04015800e002c0ac802b00260b340af819905ce001414686810dd201341cc92f525fa0bcc81180a922e9004e003800b032e0014006830f11a9001e005852d002a00cc003800102e23c1c0878037002600fc2968f07007900de372866911f5001e0198015001614b4173942b26c205cc197800700ae00dc9e1810f008a010415589f30d0219a436f842304ce02d417b80bd0b52071c02c4045800a13f423885808083002c296817300ae00cc00a8013007e00f6340868301b100de005852d02e6001ca158033002a1fb44c94033801614b401b4015801614b4019803d002a153c1469181033a10441454015807a00cc005852d000a1f6c0209181051606741878045016200543694045807a00cc8c0828b033a181400840418fb600f400293690dd100f6019800b0a5a3c1c02d902321b64604146868101b645d2019c00b0a5a029c9fd803d0066010415086710d0e4d84008842328ea0a2c0454041806600f411a800b0eba029c002803b0a5a01142a793950a020104715828a808300140ce91a300ce46748c482c90ae215cc149837c8067002c053871b006500f6005852d27f6029c15c868700a600f402d804080a70ae4343800b0a5a4fec053828b008343a48cb80db205d))) (q (ReplayFast.packedGroup 4 0x51d400782e7000a06dc00382d100160be4050807680170014168868f00020b9c0d880f5043e0624024802e800f0b9c0678267000e022c0c290db0d0a437c040900480030b9c000802b0026005c02d80150016008c00c800f04ce436a005c015001600340158001000600140268087118e015c6784015802600541c1802b0002005c02d8007000a1ba48cd9189024601c2005c003001a00ac00080170026002c002826b004211ac0ec801f0112006448b8087006200e200cc02b0002005c02d82e70022008c00780ce802f004c00180071c31004e00080030612001c002800d002604b414f82ad09e600644c48567012a1b0c930800708aa0142009c017001a00ac000800303820b9c002803b00b6004c1508025010e15c424a804d233a09c405c80ed01ea165416540138056000402d80110026008a00bc02b00020b9c00286e9051a0ab4007804b0d0a0a8401d8267019e437c0db842d05f2131c03b401580060c2400281dd04e60aec4c44013801e3cb4045400b81ee000a000c00300160184154800328ea001400587ed0dc6043c000816f065e06d400382e7287e402c8749103031604040b0400b800651d4173806b0021000e001800504a1000e009802b000a1614001800705ce02ac0d881a30dd203b40818495233a002c8fb40138026) (q (ReplayFast.packedGroup 3 0x205404e400b800e0024076809905ce06c4000818905fa129c07a95e90345002600380990002001402182f9001200d439684a700e500260038099000201cc003809905f2010c00880b70005001e0058009001e000c003811d00020b9c00280f30156061c47e81cc8017000c0038009023a0004173800b00e606c2005c00b0012003c00688fd003608ca006c003000e002408e800f00020152005c009001e000c003811d0002062473d818c80130024000800500fd0026087800700020014146804d0b1209b4227879723e5001e0008005000e002c15980088017000400380050016043c04d400b8002020a003c02b0006) (ReplayFast.packedGroup 0 0x2b000e004404c800100060b9c0028009036203b40c4800b1e7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38077 : (runProg 6 (evenMask 217) (s38077,get4 s38077 0) p38077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38077 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z6744 u68 68) u71 71),(R u1 Z4 1)⟩,⟨(R Z1196 u88 88),(R Z4702 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,Z5420,Z2209,Z2209⟩,⟨(R Z2998 u106 106),(R Z5992 u68 68),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R (R Z7094 u64 64) u71 71),(R u65 Z434 65)⟩,⟨Z1395,(R Z5115 u14 14),Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z5519,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,(R Z6185 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R Z748 u16 16),(R Z4352 u112 112),(R Z7382 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5210,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),(R Z5622 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3333,Z6424,Z3333,Z3333⟩⟩,⟨⟨Z996,(R Z4518 u102 102),(R (R (R Z7642 u28 28) u64 64) u88 88),Z996⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5311,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2782 u120 120),(R Z5745 u112 112),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3616,Z6558,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R Z6817 u64 64) u68 68),(R u65 Z32 65)⟩,⟨Z1254,(R Z5059 u14 14),Z1254,Z1254⟩,⟨Z2238,Z5442,Z2238,Z2238⟩,⟨Z3024,(R (R Z6026 u64 64) u68 68),Z3024,Z3024⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4219 u102 102),(R Z7177 u28 28),(R (R Z511 u76 76) u106 106)⟩,⟨Z1443,(R Z5136 u14 14),Z1443,Z1443⟩,⟨(R u45 Z2386 45),Z5540,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3180 u64 64),Z6228,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4383 u100 100),(R Z7517 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5233,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R Z5658 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3390,(R Z6454 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4548,(R (R Z7684 u64 64) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1826,(R Z5335 u112 112),Z1826,Z1826⟩,⟨(R u103 Z2832 103),(R (R Z5782 u100 100) u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3675,Z6590,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R Z4135 u14 14),(R Z6839 u68 68),Z88⟩,⟨(R Z1330 u28 28),(R Z5077 u14 14),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2255 12),Z5463,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3045,(R Z6080 u70 70),Z3045,Z3045⟩⟩,⟨⟨Z554,Z4248,Z7275,Z554⟩,⟨(R u29 Z1471 29),(R (R (R Z5160 u14 14) u102 102) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z5576,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3235 u64 64),Z6282,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z931,(R Z4442 u106 106),(R (R Z7577 u64 64) u88 88),Z931⟩,⟨Z1606,(R Z5253 u112 112),Z1606,Z1606⟩,⟨(R u56 Z2645 56),(R (R Z5688 u106 106) u112 112),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3491,(R (R Z6490 u64 64) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1095,(R (R Z4595 u102 102) u106 106),(R (R Z7726 u28 28) u64 64),Z1095⟩,⟨(R u109 Z1917 109),(R Z5363 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),(R Z5814 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3756,(R Z6650 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4167 u14 14),(R Z6869 u68 68),(R u12 Z150 12)⟩,⟨Z1358,(R Z5096 u14 14),Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z5496,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3079,(R Z6134 u71 71),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4294 u112 112),(R Z7337 u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1491 93),(R Z5190 u14 14),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R Z5598 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3303,Z6384,Z3303,Z3303⟩⟩,⟨⟨Z971,(R Z4486 u106 106),(R Z7604 u64 64),Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5280 u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3563,(R Z6525 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4664 u106 106),Z7780,(R Z1146 u70 70)⟩,⟨(R Z2133 u106 106),(R Z5384 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z5867 u112 112),Z2965,Z2965⟩,⟨Z3799,Z6682,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z6772 u68 68),(R u65 Z20 65)⟩,⟨(R Z1200 u71 71),(R Z4706 u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2214,Z5425,Z2214,Z2214⟩,⟨Z3005,(R Z6002 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z455,Z4202,(R (R Z7116 u71 71) u88 88),Z455⟩,⟨Z1402,(R Z5121 u14 14),Z1402,Z1402⟩,⟨Z2329,(R Z5523 u102 102),Z2329,Z2329⟩,⟨Z3099,(R Z6189 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4366,(R Z7490 u28 28),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5217 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z5640,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,Z6432,Z3351,Z3351⟩⟩,⟨⟨Z1005,(R Z4528 u106 106),(R (R Z7651 u64 64) u88 88),Z1005⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R Z5754 u100 100) u102 102) u106 106),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3620,(R Z6565 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z6822 u68 68) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R (R Z5063 u14 14) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R Z5447 u106 106),Z2242,Z2242⟩,⟨Z3029,(R Z6038 u70 70),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z516 12),(R Z4228 u106 106),(R Z7216 u28 28),(R u12 Z516 12)⟩,⟨Z1450,(R (R Z5141 u14 14) u106 106),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5549 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3195,Z6244,Z3195,Z3195⟩⟩,⟨⟨Z907,(R Z4402 u112 112),(R Z7530 u64 64),Z907⟩,⟨(R u29 Z1568 29),(R Z5237 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R (R Z5663 u100 100) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R Z6466 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1042,(R (R Z4556 u100 100) u102 102),(R Z7691 u28 28),Z1042⟩,⟨Z1833,Z5341,Z1833,Z1833⟩,⟨(R u56 Z2844 56),(R (R Z5796 u102 102) u106 106),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z3712,(R Z6598 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4143 u14 14),(R Z6846 u68 68),(R u1 Z92 1)⟩,⟨Z1341,(R Z5082 u14 14),Z1341,Z1341⟩,⟨(R u12 Z2261 12),(R (R Z5468 u100 100) u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3049,(R Z6090 u70 70),Z3049,Z3049⟩⟩,⟨⟨Z558,Z4254,(R Z7308 u88 88),Z558⟩,⟨(R u29 Z1475 29),(R (R Z5172 u14 14) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),Z5584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3244,(R Z6354 u88 88),Z3244,Z3244⟩⟩,⟨⟨Z936,(R Z4451 u112 112),(R Z7582 u28 28),Z936⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5258 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2663,Z5697,Z2663,Z2663⟩,⟨Z3501,(R Z6498 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z1111,(R (R Z4602 u102 102) u112 112),(R (R Z7732 u28 28) u64 64),Z1111⟩,⟨(R Z1945 u40 40),(R Z5368 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2942,(R Z5840 u106 106),Z2942,Z2942⟩,⟨Z3761,Z6656,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z4171 u14 14) u112 112),(R (R Z6880 u64 64) u68 68),(R (R Z244 u70 70) u71 71)⟩,⟨Z1376,(R Z5101 u14 14),Z1376,Z1376⟩,⟨(R u45 Z2312 45),(R Z5501 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3083,(R Z6150 u71 71),Z3083,Z3083⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4310,(R (R Z7342 u64 64) u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),Z5194,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z5603 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6392,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z981,(R Z4495 u112 112),(R Z7622 u64 64),Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5293 u106 106) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2736 56),(R Z5723 u102 102),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3574,(R (R Z6530 u28 28) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1151,(R Z4670 u106 106),(R Z7790 u64 64),Z1151⟩,⟨Z2151,(R Z5397 u106 106),Z2151,Z2151⟩,⟨Z2973,(R (R Z5958 u68 68) u71 71),Z2973,Z2973⟩,⟨Z3826,Z6694,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z6797 u68 68),(R u65 Z24 65)⟩,⟨Z1206,Z4723,Z1206,Z1206⟩,⟨Z2222,Z5431,Z2222,Z2222⟩,⟨Z3009,(R Z6010 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z475 12),Z4207,(R Z7138 u71 71),(R u12 Z475 12)⟩,⟨Z1407,(R Z5126 u14 14),Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z5530,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6196,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4374,(R (R Z7501 u28 28) u88 88),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1535 93),Z5222,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z5645 u112 112),Z2575,Z2575⟩,⟨Z3359,Z6440,Z3359,Z3359⟩⟩,⟨⟨Z1012,(R Z4533 u112 112),(R Z7667 u88 88),Z1012⟩,⟨Z1789,Z5321,Z1789,Z1789⟩,⟨(R u56 Z2792 56),(R (R Z5771 u100 100) u106 106),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3639,Z6574,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3950,(R (R Z6829 u28 28) u68 68),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),(R (R Z5068 u14 14) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2246 12),Z5452,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3033,(R (R Z6054 u70 70) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z520 12),(R Z4234 u112 112),(R Z7232 u88 88),(R u12 Z520 12)⟩,⟨(R Z1460 u76 76),(R Z5146 u14 14),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5556 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3207,(R Z6252 u28 28),Z3207,Z3207⟩⟩,⟨⟨Z922,Z4414,(R Z7560 u64 64),Z922⟩,⟨(R u93 Z1582 93),(R Z5242 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),(R Z5670 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R Z6474 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4568 u100 100),(R (R Z7704 u28 28) u64 64),(R u29 Z1056 29)⟩,⟨(R Z1840 u40 40),Z5350,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z5801 u102 102) u106 106),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,⟨Z3718,Z6632,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4148 u14 14),(R Z6851 u68 68),(R u1 Z102 1)⟩,⟨Z1348,(R Z5087 u14 14),Z1348,Z1348⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z5476 u102 102) u112 112),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3054,(R Z6106 u71 71),Z3054,Z3054⟩⟩,⟨⟨(R Z562 u76 76),Z4266,(R Z7319 u64 64),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5177 u14 14) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),(R Z5588 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,Z6362,Z3258,Z3258⟩⟩,⟨⟨Z957,Z4463,Z7588,Z957⟩,⟨Z1639,(R Z5263 u112 112),Z1639,Z1639⟩,⟨(R (R Z2677 u100 100) u120 120),Z5705,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3527,(R Z6510 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z1119,(R Z4620 u102 102),(R Z7740 u64 64),Z1119⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5373 u100 100) u102 102),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2952,(R (R Z5845 u106 106) u112 112),Z2952,Z2952⟩,⟨Z3765,Z6664,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4183 u14 14),(R (R Z6959 u70 70) u88 88),(R Z270 u8 8)⟩,⟨(R Z1382 u28 28),(R (R Z5105 u14 14) u100 100),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),Z5509,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,(R Z6160 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R Z7348 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5199 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R Z5610 u100 100) u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R Z6402 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z985,Z4507,(R (R Z7633 u28 28) u88 88),Z985⟩,⟨Z1723,(R Z5298 u112 112),Z1723,Z1723⟩,⟨(R u56 Z2748 56),(R Z5735 u106 106),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3589,Z6542,Z3589,Z3589⟩⟩,⟨⟨Z1160,(R Z4675 u112 112),(R Z7829 u64 64),Z1160⟩,⟨Z2158,Z5405,Z2158,Z2158⟩,⟨Z2985,(R Z5974 u68 68),Z2985,Z2985⟩,⟨Z3831,Z6704,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R (R Z6807 u28 28) u68 68),(R u65 Z28 65)⟩,⟨(R u56 Z1214 56),Z4731,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2230,Z5437,Z2230,Z2230⟩,⟨Z3018,(R Z6018 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4211,(R (R Z7166 u64 64) u71 71),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R (R Z5131 u14 14) u106 106),Z1411,Z1411⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),(R Z5535 u106 106),(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6210,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4379,(R Z7506 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5228 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R Z5653 u100 100),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,(R (R Z6449 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z1024,Z4542,(R Z7673 u88 88),Z1024⟩,⟨(R Z1815 u100 100),Z5329,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2828,(R Z5776 u100 100),Z2828,Z2828⟩,⟨Z3649,Z6582,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u14 14),(R (R Z6834 u28 28) u68 68),(R u65 Z69 65)⟩,⟨Z1324,(R Z5073 u14 14),Z1324,Z1324⟩,⟨(R u12 Z2251 12),(R Z5457 u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3038,(R Z6062 u70 70),Z3038,Z3038⟩⟩,⟨⟨Z525,Z4243,(R Z7243 u28 28),Z525⟩,⟨(R Z1465 u76 76),(R (R (R Z5152 u14 14) u100 100) u112 112),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5570 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3228,Z6270,Z3228,Z3228⟩⟩,⟨⟨Z927,Z4422,(R Z7572 u88 88),Z927⟩,⟨(R u93 Z1592 93),Z5247,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),(R (R Z5675 u102 102) u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R Z6482 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4578 u100 100),(R (R Z7717 u28 28) u64 64),(R u93 Z1077 93)⟩,⟨(R u45 Z1879 45),Z5357,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2893,(R Z5806 u102 102),Z2893,Z2893⟩,⟨Z3733,Z6640,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4162 u14 14) u106 106),(R (R Z6855 u64 64) u68 68),(R u65 Z129 65)⟩,⟨Z1354,(R Z5091 u14 14),Z1354,Z1354⟩,⟨(R u45 Z2298 45),(R Z5488 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6126 u28 28) u71 71),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4278 u102 102),(R Z7331 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),(R Z5182 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R Z5593 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,Z6374,Z3263,Z3263⟩⟩,⟨⟨Z967,Z4470,Z7593,Z967⟩,⟨(R u80 Z1651 80),(R (R Z5272 u100 100) u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2682 49),(R Z5711 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3538,(R Z6518 u28 28),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z4655 u106 106) u112 112),(R Z7762 u64 64),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2083,(R Z5379 u100 100),Z2083,Z2083⟩,⟨Z2961,(R Z5855 u112 112),Z2961,Z2961⟩,⟨Z3773,(R Z6672 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z4188 u14 14),(R (R Z7021 u64 64) u70 70),(R (R Z322 u8 8) u39 39)⟩,⟨Z1386,(R (R Z5110 u14 14) u112 112),Z1386,Z1386⟩,⟨(R u109 Z2320 109),(R Z5514 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,Z6170,Z3091,Z3091⟩⟩,⟨⟨Z724,(R Z4334 u102 102),(R Z7361 u64 64),Z724⟩,⟨(R u29 Z1504 29),Z5206,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),(R Z5615 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z6410,Z3325,Z3325⟩⟩,⟨⟨Z990,Z4512,(R (R Z7638 u28 28) u88 88),Z990⟩,⟨Z1735,(R Z5304 u112 112),Z1735,Z1735⟩,⟨Z2754,Z5740,Z2754,Z2754⟩,⟨Z3596,Z6550,Z3596,Z3596⟩⟩,⟨⟨Z1172,Z4691,(R Z7845 u64 64),Z1172⟩,⟨Z2189,(R Z5410 u112 112),Z2189,Z2189⟩,⟨Z2994,(R (R Z5984 u68 68) u88 88),Z2994,Z2994⟩,⟨Z3847,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3855,(R (R Z6753 u28 28) u68 68),(R u1 Z13 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4703 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2210,(R Z5421 u100 100),Z2210,Z2210⟩,⟨Z2999,(R Z5994 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4198,(R Z7100 u71 71),(R u65 Z440 65)⟩,⟨Z1396,(R Z5116 u14 14),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z5520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,(R Z6186 u88 88),Z3096,Z3096⟩⟩,⟨⟨Z750,Z4358,(R Z7387 u64 64),Z750⟩,⟨(R u93 Z1528 93),Z5211,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R Z5623 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3335,Z6426,Z3335,Z3335⟩⟩,⟨⟨Z999,(R Z4519 u102 102),(R Z7643 u88 88),Z999⟩,⟨(R (R Z1761 u100 100) u102 102),Z5312,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5746 u112 112),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3617,Z6560,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R (R Z6818 u28 28) u68 68) u88 88),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R Z5060 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2239,Z5443,Z2239,Z2239⟩,⟨Z3025,(R (R Z6028 u64 64) u68 68),Z3025,Z3025⟩⟩,⟨⟨Z512,(R Z4220 u102 102),(R Z7203 u88 88),Z512⟩,⟨Z1444,(R Z5137 u14 14),Z1444,Z1444⟩,⟨(R u45 Z2394 45),Z5541,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),(R Z6232 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,(R Z4388 u102 102),(R Z7519 u28 28),Z883⟩,⟨(R u29 Z1565 29),Z5234,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z5660,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3403,(R Z6456 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R Z1039 u68 68),Z4550,(R (R Z7686 u64 64) u88 88),(R Z1039 u68 68)⟩,⟨Z1827,Z5338,Z1827,Z1827⟩,⟨(R u103 Z2833 103),(R Z5786 u100 100),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3677,Z6592,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4136 u14 14),(R Z6841 u68 68),(R u1 Z89 1)⟩,⟨(R Z1331 u28 28),(R (R Z5078 u14 14) u100 100),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u12 Z2257 12),(R (R Z5464 u100 100) u102 102),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3046,(R Z6082 u70 70),Z3046,Z3046⟩⟩,⟨⟨Z555,Z4250,(R Z7277 u64 64),Z555⟩,⟨(R u29 Z1472 29),(R (R Z5162 u14 14) u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2496 49),(R Z5578 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,(R Z6292 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z932,Z4445,(R Z7578 u28 28),Z932⟩,⟨(R (R Z1627 u16 16) u28 28),Z5255,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u56 Z2646 56),(R Z5693 u112 112),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3495,(R (R Z6492 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1096,(R (R Z4596 u102 102) u106 106),(R (R Z7729 u28 28) u64 64),Z1096⟩,⟨Z1930,(R Z5364 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2933 113),(R Z5815 u102 102),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3758,(R Z6651 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4168 u14 14),(R Z6871 u68 68),(R u12 Z161 12)⟩,⟨Z1359,(R (R Z5097 u14 14) u112 112),Z1359,Z1359⟩,⟨(R u45 Z2304 45),Z5497,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R Z6142 u71 71),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4296 u112 112),(R Z7338 u88 88),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),(R Z5191 u14 14),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),(R Z5599 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6386,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z972,Z4492,Z7612,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2720 113),(R Z5719 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3564,(R Z6526 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z4666 u106 106),(R Z7781 u64 64),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2144,(R (R Z5385 u102 102) u112 112),Z2144,Z2144⟩,⟨Z2967,(R Z5868 u112 112),Z2967,Z2967⟩,⟨Z3801,(R Z6688 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z6778 u64 64) u68 68),(R u65 Z21 65)⟩,⟨Z1202,(R Z4707 u112 112),Z1202,Z1202⟩,⟨Z2217,(R Z5426 u112 112),Z2217,Z2217⟩,⟨Z3006,(R Z6004 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z459,Z4203,(R (R (R Z7117 u64 64) u71 71) u88 88),Z459⟩,⟨Z1403,(R (R Z5122 u14 14) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z5526,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3100,(R Z6190 u28 28),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z806 80),Z4368,Z7491,(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),Z5219,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),Z5641,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z6434,Z3352,Z3352⟩⟩,⟨⟨Z1008,Z4529,(R Z7654 u88 88),Z1008⟩,⟨(R Z1786 u39 39),Z5316,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2787,(R (R (R Z5756 u100 100) u102 102) u112 112),Z2787,Z2787⟩,⟨Z3632,(R Z6566 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R (R Z6823 u68 68) u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z5064 u14 14) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,Z5448,Z2243,Z2243⟩,⟨Z3030,(R Z6046 u70 70),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z517 12),Z4231,Z7224,(R u12 Z517 12)⟩,⟨Z1452,(R Z5142 u14 14),Z1452,Z1452⟩,⟨(R u109 Z2420 109),(R (R Z5552 u102 102) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3198,(R Z6246 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z908,(R Z4403 u112 112),Z7532,Z908⟩,⟨(R u29 Z1569 29),(R Z5238 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R Z5666 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R Z6468 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4561 u100 100) u106 106),(R (R Z7696 u28 28) u64 64),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5342 u100 100),Z1834,Z1834⟩,⟨(R u56 Z2847 56),(R (R (R Z5797 u102 102) u106 106) u112 112),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z3713,(R Z6599 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4144 u14 14),(R (R Z6847 u64 64) u68 68),(R u1 Z99 1)⟩,⟨Z1342,(R (R Z5083 u14 14) u112 112),Z1342,Z1342⟩,⟨(R u12 Z2262 12),(R Z5471 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3050,(R Z6094 u70 70),Z3050,Z3050⟩⟩,⟨⟨(R Z559 u76 76),Z4257,(R Z7309 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),(R (R (R Z5173 u14 14) u106 106) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),Z5585,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3245,(R Z6356 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z941,(R Z4452 u112 112),(R Z7585 u28 28),Z941⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5259 u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2669,(R Z5699 u112 112),Z2669,Z2669⟩,⟨Z3505,(R Z6500 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z1114,(R (R Z4603 u102 102) u112 112),Z7734,Z1114⟩,⟨(R Z1947 u40 40),Z5370,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2946,(R Z5841 u106 106),Z2946,Z2946⟩,⟨Z3762,Z6658,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z257,(R (R Z4172 u14 14) u112 112),(R Z6925 u70 70),Z257⟩,⟨Z1378,(R Z5102 u14 14),Z1378,Z1378⟩,⟨(R u109 Z2313 109),(R Z5502 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3084,(R Z6154 u71 71),Z3084,Z3084⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4312,(R Z7344 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5196,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,Z5605,Z2522,Z2522⟩,⟨(R (R Z3315 u112 112) u120 120),Z6394,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z982,(R Z4496 u112 112),Z7623,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5295 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2737 56),(R Z5724 u102 102),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3575,(R (R Z6532 u28 28) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1154,(R Z4671 u106 106),Z7818,Z1154⟩,⟨Z2152,(R (R Z5398 u106 106) u112 112),Z2152,Z2152⟩,⟨Z2976,(R (R Z5960 u68 68) u71 71),Z2976,Z2976⟩,⟨Z3827,Z6696,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z6799 u68 68),(R u65 Z25 65)⟩,⟨(R u56 Z1208 56),Z4726,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2223,Z5432,Z2223,Z2223⟩,⟨Z3011,(R Z6012 u68 68),Z3011,Z3011⟩⟩,⟨⟨Z491,Z4208,(R Z7152 u71 71),Z491⟩,⟨Z1408,(R Z5127 u14 14),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z5531,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6198,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4376,(R Z7502 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5223,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),(R Z5646 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,Z6444,Z3372,Z3372⟩⟩,⟨⟨(R Z1015 u28 28),(R Z4534 u112 112),(R Z7668 u88 88),(R Z1015 u28 28)⟩,⟨(R Z1791 u39 39),(R Z5322 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2794 56),(R (R Z5772 u100 100) u106 106),(R u56 Z2794 56),(R u56 Z2794 56)⟩,⟨Z3642,Z6576,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u14 14),(R (R Z6830 u28 28) u68 68),(R u1 Z42 1)⟩,⟨Z1304,(R Z5070 u14 14),Z1304,Z1304⟩,⟨Z2247,Z5453,Z2247,Z2247⟩,⟨Z3034,(R (R Z6056 u70 70) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z521 12),(R Z4235 u112 112),(R Z7235 u88 88),(R u12 Z521 12)⟩,⟨(R Z1462 u76 76),(R Z5147 u14 14),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2424 109),(R Z5557 u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3208,Z6254,Z3208,Z3208⟩⟩,⟨⟨Z923,Z4415,(R (R Z7567 u28 28) u88 88),Z923⟩,⟨(R u93 Z1583 93),Z5244,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),(R Z5671 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z6476 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4570 u100 100) u112 112),(R Z7712 u28 28),(R u29 Z1057 29)⟩,⟨(R Z1843 u40 40),Z5351,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z5802 u102 102) u112 112),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨Z3719,Z6634,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4152 u14 14) u100 100),(R Z6852 u68 68),(R u1 Z103 1)⟩,⟨Z1349,(R Z5088 u14 14),Z1349,Z1349⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5478 u102 102),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3055,(R Z6114 u71 71),Z3055,Z3055⟩⟩,⟨⟨(R Z563 u76 76),Z4270,(R Z7320 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5178 u14 14) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R Z5589 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3259,Z6364,Z3259,Z3259⟩⟩,⟨⟨Z959,Z4466,Z7590,Z959⟩,⟨(R u80 Z1642 80),Z5265,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2678 u100 100),Z5707,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3528,(R Z6512 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z1121,(R Z4651 u106 106),Z7748,Z1121⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5375 u100 100) u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2953,(R (R Z5846 u106 106) u112 112),Z2953,Z2953⟩,⟨Z3767,Z6666,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z314,(R Z4184 u14 14),(R (R (R Z6971 u28 28) u70 70) u88 88),Z314⟩,⟨(R Z1383 u28 28),(R (R Z5106 u14 14) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),Z5510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3088,(R Z6162 u71 71),Z3088,Z3088⟩⟩,⟨⟨(R u80 Z710 80),Z4322,(R Z7350 u28 28),(R u80 Z710 80)⟩,⟨Z1500,Z5202,Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R Z5611 u100 100),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R Z6404 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z986,Z4508,(R (R Z7634 u28 28) u88 88),Z986⟩,⟨Z1725,Z5300,Z1725,Z1725⟩,⟨(R u56 Z2749 56),(R Z5736 u106 106),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3591,Z6544,Z3591,Z3591⟩⟩,⟨⟨Z1167,(R Z4676 u112 112),(R Z7831 u64 64),Z1167⟩,⟨Z2159,Z5406,Z2159,Z2159⟩,⟨Z2987,(R Z5978 u68 68),Z2987,Z2987⟩,⟨Z3842,(R Z6708 u64 64),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R Z6808 u68 68),(R u65 Z29 65)⟩,⟨(R u56 Z1216 56),Z4732,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2235,(R Z5438 u112 112),Z2235,Z2235⟩,⟨Z3020,(R Z6020 u68 68),Z3020,Z3020⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4212,(R (R Z7169 u64 64) u71 71),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R Z5132 u14 14),Z1412,Z1412⟩,⟨Z2382,Z5536,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6212,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4380,(R (R Z7511 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5229,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R Z5654 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3384,(R (R Z6450 u28 28) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z1030,Z4543,(R (R Z7677 u64 64) u88 88),Z1030⟩,⟨Z1820,(R Z5330 u100 100),Z1820,Z1820⟩,⟨(R u103 Z2829 103),(R Z5777 u100 100),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3651,Z6584,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u14 14),(R (R Z6836 u28 28) u68 68),(R u65 Z70 65)⟩,⟨Z1327,(R Z5074 u14 14),Z1327,Z1327⟩,⟨(R u12 Z2252 12),Z5458,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3042,(R Z6066 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z531,Z4244,(R Z7245 u28 28),Z531⟩,⟨(R u29 Z1468 29),(R (R Z5156 u14 14) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5572 u112 112),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3232 u64 64),Z6272,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z928,Z4425,(R Z7573 u88 88),Z928⟩,⟨(R u93 Z1593 93),(R Z5248 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R Z5677 u102 102),Z2628,Z2628⟩,⟨Z3467,(R Z6484 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4580 u100 100),(R Z7718 u28 28),(R u93 Z1082 93)⟩,⟨(R u45 Z1880 45),(R Z5358 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2895 49),(R (R Z5808 u102 102) u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3735,Z6644,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4163 u14 14) u106 106),(R Z6863 u68 68),(R u65 Z130 65)⟩,⟨Z1355,(R (R Z5092 u14 14) u100 100),Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R (R Z5489 u106 106) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6128 u28 28) u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4290,(R (R Z7332 u28 28) u88 88),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),(R (R Z5184 u14 14) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z5595,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3291,Z6376,Z3291,Z3291⟩⟩,⟨⟨Z968,Z4471,Z7595,Z968⟩,⟨(R Z1654 u88 88),(R Z5276 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2705,(R (R Z5712 u100 100) u112 112),Z2705,Z2705⟩,⟨Z3540,(R Z6520 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4656 u106 106) u112 112),Z7776,(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5380 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,(R Z5856 u112 112),Z2962,Z2962⟩,⟨Z3774,Z6674,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4190,(R (R Z7042 u28 28) u71 71),(R (R Z323 u8 8) u39 39)⟩,⟨Z1388,(R Z5112 u14 14),Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z5515,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,Z6172,Z3092,Z3092⟩⟩,⟨⟨(R Z745 u16 16),(R Z4336 u102 102),Z7377,(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),Z5207,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R Z5618 u102 102) u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z6412,Z3326,Z3326⟩⟩,⟨⟨Z992,(R Z4513 u100 100),(R (R Z7639 u28 28) u88 88),Z992⟩,⟨Z1736,(R Z5305 u112 112),Z1736,Z1736⟩,⟨Z2769,Z5741,Z2769,Z2769⟩,⟨Z3613,Z6552,Z3613,Z3613⟩⟩,⟨⟨Z1173,(R Z4698 u112 112),(R Z7847 u64 64),Z1173⟩,⟨Z2197,(R Z5411 u112 112),Z2197,Z2197⟩,⟨(R Z2995 u106 106),(R (R Z5986 u28 28) u68 68),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z3848,(R (R Z6739 u68 68) u71 71),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3856,(R (R Z6767 u68 68) u88 88),(R u1 Z18 1)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z4704 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2211,(R Z5422 u102 102),Z2211,Z2211⟩,⟨Z3002,(R Z5996 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),Z4199,(R (R Z7106 u64 64) u71 71),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5117 u14 14) u100 100),Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z5521,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,(R Z6187 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u80 Z756 80),Z4362,(R Z7391 u64 64),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R Z5213 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),(R (R Z5633 u106 106) u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,Z6428,Z3339,Z3339⟩⟩,⟨⟨Z1001,(R Z4526 u106 106),(R Z7646 u88 88),Z1001⟩,⟨(R (R Z1762 u100 100) u106 106),Z5313,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2784 u102 102) u120 120),Z5751,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3618,Z6562,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z6819 u68 68) u88 88),Z35⟩,⟨(R u29 Z1266 29),(R Z5061 u14 14),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2240,(R Z5444 u100 100),Z2240,Z2240⟩,⟨Z3026,(R (R Z6030 u70 70) u71 71),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z513 12),(R Z4226 u106 106),Z7209,(R u12 Z513 12)⟩,⟨Z1446,(R (R Z5138 u14 14) u100 100),Z1446,Z1446⟩,⟨(R u45 Z2395 45),(R (R Z5544 u100 100) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3182 u64 64),Z6238,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,(R Z4396 u106 106),(R Z7520 u28 28),Z894⟩,⟨(R u29 Z1566 29),Z5235,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z5661,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3432,(R Z6458 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4551,(R (R Z7687 u64 64) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1828,Z5339,Z1828,Z1828⟩,⟨(R Z2835 u120 120),(R Z5787 u100 100),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3708,Z6594,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4138 u14 14),(R Z6842 u68 68),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),(R (R Z5079 u14 14) u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2258 12),(R (R Z5466 u100 100) u106 106),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3047,(R Z6084 u70 70),Z3047,Z3047⟩⟩,⟨⟨Z556,Z4251,Z7284,Z556⟩,⟨(R u29 Z1473 29),(R (R Z5163 u14 14) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R Z5579 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3242,Z6350,Z3242,Z3242⟩⟩,⟨⟨Z933,(R Z4449 u112 112),(R Z7579 u28 28),Z933⟩,⟨(R (R Z1628 u28 28) u64 64),Z5256,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u56 Z2647 56),Z5695,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3498,(R Z6494 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z1107,(R Z4599 u102 102),(R Z7730 u28 28),Z1107⟩,⟨Z1931,(R Z5366 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2934 113),(R Z5816 u102 102),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3759,(R Z6652 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4169 u14 14) u112 112),(R (R Z6873 u64 64) u68 68),(R Z164 u8 8)⟩,⟨Z1360,(R Z5099 u14 14),Z1360,Z1360⟩,⟨(R u45 Z2305 45),Z5498,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3081,(R Z6146 u71 71),Z3081,Z3081⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4302,(R Z7340 u88 88),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),(R Z5192 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R Z5601 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3312 u120 120),Z6388,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z979,(R Z4493 u112 112),Z7614,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2731,(R (R Z5720 u102 102) u112 112),Z2731,Z2731⟩,⟨Z3566,(R Z6527 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z1148,(R Z4667 u106 106),Z7782,Z1148⟩,⟨Z2147,(R Z5387 u102 102),Z2147,Z2147⟩,⟨Z2968,Z5872,Z2968,Z2968⟩,⟨Z3803,Z6690,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R Z6794 u68 68) u88 88),(R u65 Z22 65)⟩,⟨Z1203,(R Z4708 u112 112),Z1203,Z1203⟩,⟨Z2219,Z5429,Z2219,Z2219⟩,⟨Z3007,(R Z6006 u68 68),Z3007,Z3007⟩⟩,⟨⟨(R u12 Z462 12),Z4204,(R (R (R Z7127 u28 28) u64 64) u71 71),(R u12 Z462 12)⟩,⟨Z1404,(R Z5124 u14 14),Z1404,Z1404⟩,⟨(R u45 Z2331 45),(R Z5527 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,(R Z6192 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4369,Z7494,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1533 93),Z5220,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z5642,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,Z6436,Z3353,Z3353⟩⟩,⟨⟨(R Z1010 u28 28),Z4531,(R Z7655 u88 88),(R Z1010 u28 28)⟩,⟨(R Z1787 u39 39),(R Z5317 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2789 56),(R (R Z5768 u100 100) u106 106),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3633,(R Z6567 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z6824 u68 68) u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R (R Z5066 u14 14) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,(R Z5449 u112 112),Z2244,Z2244⟩,⟨Z3031,(R Z6048 u70 70),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z518 12),Z4232,(R (R Z7227 u28 28) u88 88),(R u12 Z518 12)⟩,⟨Z1454,(R (R Z5143 u14 14) u112 112),Z1454,Z1454⟩,⟨(R u109 Z2421 109),(R Z5553 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3201,(R Z6250 u28 28),Z3201,Z3201⟩⟩,⟨⟨Z920,(R Z4404 u112 112),Z7546,Z920⟩,⟨(R u93 Z1580 93),(R Z5240 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R Z6470 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4563 u100 100) u106 106),(R Z7698 u28 28),(R u29 Z1050 29)⟩,⟨Z1838,(R Z5347 u112 112),Z1838,Z1838⟩,⟨(R u56 Z2853 56),(R (R Z5799 u102 102) u106 106),(R u56 Z2853 56),(R u56 Z2853 56)⟩,⟨Z3715,(R Z6600 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4146 u14 14),(R Z6849 u68 68),(R u1 Z100 1)⟩,⟨Z1346,(R Z5085 u14 14),Z1346,Z1346⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R Z5474 u102 102) u106 106),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3051,(R (R Z6098 u64 64) u70 70),Z3051,Z3051⟩⟩,⟨⟨(R Z560 u76 76),Z4258,Z7313,(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5175 u14 14) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z5586,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3246,(R Z6358 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z944,Z4458,(R Z7586 u28 28),Z944⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5261 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5700 u112 112),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3506,(R Z6506 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z1117,(R (R Z4604 u102 102) u112 112),Z7735,Z1117⟩,⟨(R Z1950 u40 40),Z5371,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2949,(R Z5842 u106 106),Z2949,Z2949⟩,⟨Z3763,Z6660,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z266,(R Z4178 u14 14),(R (R Z6931 u64 64) u70 70),Z266⟩,⟨Z1380,(R Z5103 u14 14),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z5507,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3085,(R Z6156 u71 71),Z3085,Z3085⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R Z7346 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5197,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z5606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6398 u64 64),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z983,Z4502,(R Z7626 u64 64),Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2742,(R Z5732 u106 106),Z2742,Z2742⟩,⟨Z3577,Z6534,Z3577,Z3577⟩⟩,⟨⟨Z1155,(R Z4672 u106 106),(R Z7822 u64 64),Z1155⟩,⟨Z2156,(R Z5401 u106 106),Z2156,Z2156⟩,⟨Z2979,(R Z5962 u68 68),Z2979,Z2979⟩,⟨Z3829,(R Z6698 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R (R Z6805 u64 64) u68 68),(R u65 Z26 65)⟩,⟨(R u56 Z1210 56),Z4727,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2224,(R Z5434 u102 102),Z2224,Z2224⟩,⟨Z3012,(R Z6014 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z502,Z4209,(R Z7154 u71 71),Z502⟩,⟨Z1409,(R (R Z5128 u14 14) u100 100),Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z5532 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6200,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4377,(R Z7503 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,Z5224,Z1552,Z1552⟩,⟨(R u49 Z2577 49),Z5650,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3373,(R Z6446 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1017,(R Z4535 u112 112),(R Z7669 u88 88),Z1017⟩,⟨(R u103 Z1808 103),Z5325,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2796 56),(R (R Z5773 u100 100) u106 106),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3644,Z6578,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4123 u14 14),(R (R Z6832 u28 28) u68 68),(R u1 Z44 1)⟩,⟨Z1307,(R Z5071 u14 14),Z1307,Z1307⟩,⟨Z2248,(R Z5454 u100 100),Z2248,Z2248⟩,⟨Z3035,(R (R Z6058 u28 28) u70 70),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z522 12),(R Z4236 u112 112),(R (R Z7237 u64 64) u88 88),(R u12 Z522 12)⟩,⟨(R Z1463 u76 76),(R (R (R Z5148 u14 14) u100 100) u102 102),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5558 u102 102),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3209,Z6258,Z3209,Z3209⟩⟩,⟨⟨Z924,Z4418,(R Z7568 u88 88),Z924⟩,⟨(R u93 Z1590 93),Z5245,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R (R Z5673 u102 102) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,(R Z6478 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4571 u100 100) u112 112),(R Z7714 u28 28),(R u93 Z1070 93)⟩,⟨(R Z1844 u40 40),Z5352,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z5804 u102 102),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨Z3722,Z6636,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4154 u14 14) u102 102),(R Z6853 u68 68),(R u1 Z104 1)⟩,⟨Z1350,(R Z5089 u14 14),Z1350,Z1350⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z5479 u102 102),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3060,(R Z6118 u71 71),Z3060,Z3060⟩⟩,⟨⟨Z564,Z4271,(R Z7321 u28 28),Z564⟩,⟨(R u93 Z1485 93),(R Z5180 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z5591 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3260,Z6366,Z3260,Z3260⟩⟩,⟨⟨Z960,Z4467,Z7591,Z960⟩,⟨(R u80 Z1644 80),Z5266,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2679 u100 100) u120 120),(R (R Z5708 u100 100) u102 102),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3531,(R Z6514 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z1128,(R Z4652 u106 106),(R Z7753 u64 64),Z1128⟩,⟨(R u103 Z2015 103),(R Z5376 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2958,(R Z5852 u106 106),Z2958,Z2958⟩,⟨Z3769,Z6668,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z317,(R Z4186 u14 14),(R (R (R Z6991 u28 28) u64 64) u70 70),Z317⟩,⟨(R Z1384 u28 28),(R (R Z5108 u14 14) u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R Z5511 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,(R (R Z6166 u64 64) u71 71),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z713 80),Z4326,(R (R Z7352 u28 28) u64 64),(R u80 Z713 80)⟩,⟨(R u29 Z1501 29),(R Z5203 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R (R Z5612 u100 100) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3320,(R Z6406 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z988,Z4510,(R (R Z7636 u28 28) u88 88),Z988⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨(R u56 Z2750 56),(R Z5737 u106 106),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3593,Z6546,Z3593,Z3593⟩⟩,⟨⟨Z1170,Z4687,(R Z7832 u64 64),Z1170⟩,⟨Z2160,Z5407,Z2160,Z2160⟩,⟨Z2990,(R Z5980 u68 68),Z2990,Z2990⟩,⟨Z3843,(R Z6710 u64 64),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R Z6809 u68 68),(R u65 Z30 65)⟩,⟨(R u56 Z1219 56),(R Z5057 u14 14),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2236,Z5440,Z2236,Z2236⟩,⟨Z3022,(R Z6022 u68 68),Z3022,Z3022⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4213 u100 100),(R (R Z7172 u64 64) u71 71),(R (R Z509 u76 76) u106 106)⟩,⟨Z1440,(R (R Z5133 u14 14) u112 112),Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R Z5537 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z6214,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4381 u100 100),(R Z7515 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5230 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R Z5656 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3385,(R (R Z6451 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4546,(R (R Z7681 u64 64) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1821,(R Z5333 u106 106),Z1821,Z1821⟩,⟨(R u103 Z2830 103),(R (R Z5780 u100 100) u112 112),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3656,Z6586,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u14 14),(R (R Z6837 u28 28) u68 68),(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),(R Z5075 u14 14),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2253,(R Z5459 u112 112),Z2253,Z2253⟩,⟨Z3043,(R Z6074 u70 70),Z3043,Z3043⟩⟩,⟨⟨Z550,Z4246,(R (R Z7247 u28 28) u64 64),Z550⟩,⟨(R u29 Z1469 29),(R (R (R Z5158 u14 14) u102 102) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5574,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3233 u64 64),Z6274,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z929,Z4426,(R Z7575 u88 88),Z929⟩,⟨(R u93 Z1594 93),(R Z5249 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u56 Z2634 56),(R Z5678 u102 102),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3488,(R Z6486 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4584 u100 100),(R (R Z7722 u28 28) u64 64),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5361,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2921 113),(R (R Z5809 u102 102) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3737,Z6648,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4164 u14 14) u106 106),(R Z6864 u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨Z1356,(R (R Z5093 u14 14) u102 102),Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R Z5492 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6130 u71 71),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4292,(R Z7333 u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),(R (R Z5185 u14 14) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z5596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3294,Z6378,Z3294,Z3294⟩⟩,⟨⟨Z969,Z4472,(R Z7596 u64 64),Z969⟩,⟨Z1659,(R (R Z5278 u102 102) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2708 113),(R Z5715 u100 100),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3547,(R Z6522 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z4662 u106 106),Z7777,(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2121 109),(R Z5381 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2963,Z5860,Z2963,Z2963⟩,⟨Z3793,Z6676,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4194,(R (R Z7057 u28 28) u71 71),(R u1 Z408 1)⟩,⟨Z1391,(R Z5113 u14 14),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z5516 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,Z6182,Z3093,Z3093⟩⟩,⟨⟨(R Z746 u16 16),(R Z4350 u112 112),Z7378,(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),(R Z5619 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,Z6414,Z3327,Z3327⟩⟩,⟨⟨Z993,(R Z4514 u100 100),(R (R Z7640 u28 28) u88 88),Z993⟩,⟨Z1737,(R Z5306 u112 112),Z1737,Z1737⟩,⟨Z2778,Z5742,Z2778,Z2778⟩,⟨Z3614,Z6554,Z3614,Z3614⟩⟩,⟨⟨Z1187,(R Z4699 u112 112),Z1187,Z1187⟩,⟨Z2198,Z5418,Z2198,Z2198⟩,⟨(R Z2996 u106 106),(R (R Z5988 u28 28) u68 68),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z3850,(R (R Z6741 u68 68) u71 71),Z3850,Z3850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R Z6768 u28 28) u68 68),(R u65 Z19 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4705 u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2212,(R Z5424 u106 106),Z2212,Z2212⟩,⟨Z3003,(R Z6001 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z446 65),Z4200,(R (R Z7111 u71 71) u88 88),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5118 u14 14) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2328 109),(R Z5522 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,(R Z6188 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R Z776 u71 71),Z4364,(R Z7489 u88 88),(R Z776 u71 71)⟩,⟨(R u93 Z1530 93),Z5216,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),(R Z5638 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3341,Z6430,Z3341,Z3341⟩⟩,⟨⟨Z1002,(R Z4527 u106 106),(R Z7647 u88 88),Z1002⟩,⟨(R (R Z1763 u102 102) u106 106),Z5314,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2785 u102 102),Z5752,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3619,Z6564,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z6820 u68 68) u88 88),(R u1 Z36 1)⟩,⟨Z1278,(R Z5062 u14 14),Z1278,Z1278⟩,⟨Z2241,(R Z5445 u102 102),Z2241,Z2241⟩,⟨Z3028,(R Z6034 u70 70),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z515 12),(R Z4227 u106 106),(R Z7215 u88 88),(R u12 Z515 12)⟩,⟨Z1448,(R (R Z5139 u14 14) u102 102),Z1448,Z1448⟩,⟨(R u45 Z2398 45),(R (R Z5546 u100 100) u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3183,Z6242,Z3183,Z3183⟩⟩,⟨⟨Z906,Z4400,(R (R Z7521 u28 28) u64 64),Z906⟩,⟨(R u29 Z1567 29),Z5236,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z5662,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R Z6460 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4552,(R Z7690 u28 28),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1832,Z5340,Z1832,Z1832⟩,⟨(R u56 Z2841 56),(R Z5788 u100 100),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3710,Z6596,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4142 u14 14),(R Z6843 u68 68),(R u1 Z91 1)⟩,⟨Z1335,(R (R Z5081 u14 14) u106 106),Z1335,Z1335⟩,⟨(R u12 Z2260 12),(R Z5467 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3048,(R Z6086 u70 70),Z3048,Z3048⟩⟩,⟨⟨Z557,Z4252,(R Z7286 u64 64),Z557⟩,⟨(R u29 Z1474 29),(R (R Z5164 u14 14) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2498 49),(R Z5580 u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3243,Z6352,Z3243,Z3243⟩⟩,⟨⟨Z934,(R Z4450 u112 112),(R Z7581 u28 28),Z934⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5257,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2652,Z5696,Z2652,Z2652⟩,⟨Z3500,(R Z6496 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z1108,(R Z4600 u102 102),(R (R Z7731 u28 28) u64 64),Z1108⟩,⟨Z1943,Z5367,Z1943,Z1943⟩,⟨(R u113 Z2939 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3760,Z6654,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4170 u14 14) u112 112),(R (R Z6877 u64 64) u68 68),(R u1 Z195 1)⟩,⟨Z1375,(R Z5100 u14 14),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z5500 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R Z6148 u71 71),Z3082,Z3082⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4306,(R Z7341 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5193,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2520 113),Z5602,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3313 u112 112),Z6390,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z980,(R Z4494 u112 112),(R Z7617 u64 64),Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5284 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,(R Z5722 u102 102),Z2734,Z2734⟩,⟨Z3572,(R Z6528 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z1149,(R Z4668 u106 106),(R Z7786 u64 64),Z1149⟩,⟨Z2150,(R Z5388 u102 102),Z2150,Z2150⟩,⟨Z2970,(R (R Z5954 u68 68) u70 70),Z2970,Z2970⟩,⟨Z3823,Z6692,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R (R Z6795 u28 28) u68 68),(R u65 Z23 65)⟩,⟨(R u56 Z1205 56),Z4722,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2220,Z5430,Z2220,Z2220⟩,⟨Z3008,(R Z6008 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u12 Z473 12),Z4206,(R (R Z7136 u64 64) u71 71),(R u12 Z473 12)⟩,⟨Z1406,(R Z5125 u14 14),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z5529,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6194,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4370,(R Z7500 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1534 93),Z5221,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),(R Z5644 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,Z6438,Z3357,Z3357⟩⟩,⟨⟨(R Z1011 u28 28),Z4532,(R (R Z7659 u64 64) u88 88),(R Z1011 u28 28)⟩,⟨(R Z1788 u39 39),(R Z5318 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2791 56),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3635,(R Z6568 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R (R Z6828 u64 64) u68 68) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R Z5067 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2245,Z5451,Z2245,Z2245⟩,⟨Z3032,(R Z6050 u70 70),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z519 12),(R Z4233 u112 112),(R Z7231 u88 88),(R u12 Z519 12)⟩,⟨Z1457,(R Z5145 u14 14),Z1457,Z1457⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5554 u102 102) u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3206,(R Z6251 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z921,Z4410,(R Z7551 u64 64),Z921⟩,⟨(R u93 Z1581 93),Z5241,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R Z5669 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R Z6472 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4564 u100 100) u106 106),(R Z7699 u28 28),(R u29 Z1051 29)⟩,⟨(R Z1839 u40 40),Z5349,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z5800 u102 102) u106 106),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨Z3716,Z6630,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4147 u14 14),(R Z6850 u68 68),(R u1 Z101 1)⟩,⟨Z1347,(R Z5086 u14 14),Z1347,Z1347⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5475 u102 102),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3052,(R (R Z6100 u64 64) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z561 u76 76),Z4265,Z7318,(R Z561 u76 76)⟩,⟨(R u29 Z1481 29),(R (R Z5176 u14 14) u106 106),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2508 113),Z5587,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3254,(R Z6360 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z954,Z4462,(R (R Z7587 u28 28) u64 64),Z954⟩,⟨(R u80 Z1638 80),Z5262,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2676 u120 120),(R Z5701 u112 112),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3512,(R Z6508 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z1118,(R Z4619 u102 102),Z7736,Z1118⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5372,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2950,(R (R Z5844 u106 106) u112 112),Z2950,Z2950⟩,⟨Z3764,Z6662,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4182 u14 14),(R (R Z6947 u70 70) u88 88),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1381 u28 28),(R Z5104 u14 14),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),Z5508,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3086,(R Z6158 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R Z7347 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5198 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z5607,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z6400 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z984,Z4506,(R Z7629 u64 64),Z984⟩,⟨Z1712,(R Z5297 u106 106),Z1712,Z1712⟩,⟨Z2743,(R (R Z5733 u106 106) u112 112),Z2743,Z2743⟩,⟨Z3578,Z6536,Z3578,Z3578⟩⟩,⟨⟨Z1158,(R Z4674 u112 112),(R Z7826 u64 64),Z1158⟩,⟨Z2157,(R Z5403 u112 112),Z2157,Z2157⟩,⟨Z2983,(R Z5966 u68 68),Z2983,Z2983⟩,⟨Z3830,(R Z6700 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R (R Z6806 u68 68) u88 88),(R u65 Z27 65)⟩,⟨Z1212,Z4730,Z1212,Z1212⟩,⟨Z2225,(R Z5436 u106 106),Z2225,Z2225⟩,⟨Z3017,(R Z6016 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R Z506 u76 76),Z4210,(R (R Z7157 u64 64) u71 71),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5129 u14 14) u102 102),Z1410,Z1410⟩,⟨(R u109 Z2365 109),(R Z5533 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6208,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4378,(R Z7505 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R Z5226 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z5652,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,(R Z6448 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1019,(R Z4536 u112 112),(R (R Z7672 u64 64) u88 88),Z1019⟩,⟨(R u103 Z1809 103),Z5328,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2827 103),(R (R Z5774 u100 100) u112 112),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3645,Z6580,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u14 14),(R (R Z6833 u28 28) u68 68),(R u1 Z45 1)⟩,⟨Z1316,(R Z5072 u14 14),Z1316,Z1316⟩,⟨(R u12 Z2249 12),(R Z5455 u102 102),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3037,(R (R Z6060 u28 28) u70 70),Z3037,Z3037⟩⟩,⟨⟨Z524,Z4242,(R Z7241 u28 28),Z524⟩,⟨(R Z1464 u76 76),(R (R (R Z5150 u14 14) u100 100) u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5567 u106 106) u112 112),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3211,Z6266,Z3211,Z3211⟩⟩,⟨⟨Z926,Z4420,(R Z7571 u88 88),Z926⟩,⟨(R u93 Z1591 93),Z5246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),(R Z5674 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R Z6480 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4572 u100 100) u112 112),(R Z7716 u28 28),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5353 u100 100),Z1871,Z1871⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z5805 u102 102),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨Z3724,Z6638,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4156 u14 14) u102 102),(R Z6854 u68 68),(R u65 Z128 65)⟩,⟨Z1353,(R Z5090 u14 14),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z5480 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3066,(R (R Z6122 u71 71) u88 88),Z3066,Z3066⟩⟩,⟨⟨(R u12 Z567 12),(R Z4274 u100 100),Z7330,(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R Z5181 u14 14),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z5592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3261,Z6368,Z3261,Z3261⟩⟩,⟨⟨Z962,Z4469,Z7592,Z962⟩,⟨(R u80 Z1648 80),Z5267,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2680 u100 100) u120 120),(R (R Z5710 u100 100) u106 106),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3536,(R Z6516 u28 28),Z3536,Z3536⟩⟩,⟨⟨Z1139,(R (R Z4654 u106 106) u112 112),(R Z7758 u64 64),Z1139⟩,⟨(R u103 (R Z2029 u71 71) 103),(R (R Z5377 u100 100) u112 112),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2959,(R Z5854 u112 112),Z2959,Z2959⟩,⟨Z3771,(R Z6670 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4187 u14 14),(R Z7016 u70 70),(R Z321 u8 8)⟩,⟨(R Z1385 u28 28),(R Z5109 u14 14),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5512 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,(R (R Z6168 u64 64) u71 71),Z3090,Z3090⟩⟩,⟨⟨(R Z722 u70 70),(R Z4332 u100 100),Z7355,(R Z722 u70 70)⟩,⟨(R u29 Z1502 29),Z5205,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),(R Z5614 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3321,(R Z6408 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z989,Z4511,(R (R Z7637 u28 28) u88 88),Z989⟩,⟨Z1730,Z5302,Z1730,Z1730⟩,⟨Z2751,(R Z5738 u112 112),Z2751,Z2751⟩,⟨Z3595,Z6548,Z3595,Z3595⟩⟩,⟨⟨Z1171,Z4688,(R Z7836 u64 64),Z1171⟩,⟨Z2162,(R Z5409 u112 112),Z2162,Z2162⟩,⟨(R Z2993 u106 106),(R (R Z5982 u68 68) u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z3845,(R Z6712 u64 64),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R Z6811 u68 68),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),(R Z5058 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2237,Z5441,Z2237,Z2237⟩,⟨Z3023,(R Z6024 u68 68),Z3023,Z3023⟩⟩,⟨⟨(R Z510 u106 106),(R Z4216 u100 100),(R Z7176 u88 88),(R Z510 u106 106)⟩,⟨Z1441,(R Z5135 u14 14),Z1441,Z1441⟩,⟨(R u45 Z2385 45),Z5539,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6218,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4382 u100 100),(R Z7516 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5232,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),Z5657,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3386,(R (R Z6452 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R Z1037 u88 88),Z4547,(R Z7683 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5334,Z1822,Z1822⟩,⟨Z2831,(R (R Z5781 u100 100) u112 112),Z2831,Z2831⟩,⟨Z3672,Z6588,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4134 u14 14),(R (R (R Z6838 u28 28) u64 64) u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1329 u28 28),(R Z5076 u14 14),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2254,Z5462,Z2254,Z2254⟩,⟨Z3044,(R Z6078 u70 70),Z3044,Z3044⟩⟩,⟨⟨Z551,Z4247,Z7272,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5159 u14 14) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5575,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3234 u64 64),Z6278,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z930,Z4427,(R Z7576 u88 88),Z930⟩,⟨(R u93 Z1595 93),Z5252,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u56 Z2641 56),(R Z5679 u102 102),(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3489,(R Z6488 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1091,(R Z4586 u100 100),(R Z7724 u28 28),Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5362,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2927 113),(R (R Z5810 u102 102) u112 112),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3741,(R Z6649 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4166 u14 14),(R (R Z6868 u64 64) u68 68),(R u12 Z149 12)⟩,⟨Z1357,(R (R Z5095 u14 14) u106 106),Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R Z5494 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6132 u71 71),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4293 u112 112),(R Z7336 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R (R Z5186 u14 14) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z5597,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3297,Z6382,Z3297,Z3297⟩⟩,⟨⟨Z970,(R Z4476 u100 100),Z7598,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5279 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R Z5716 u100 100),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3555,(R Z6524 u28 28),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z4663 u106 106),Z7778,(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5383 u102 102) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R Z5866 u112 112),Z2964,Z2964⟩,⟨Z3794,Z6678,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z429,Z4195,(R (R Z7067 u64 64) u71 71),Z429⟩,⟨Z1394,(R Z5114 u14 14),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z5518,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,Z6184,Z3094,Z3094⟩⟩,⟨⟨(R Z747 u16 16),(R Z4351 u112 112),Z7380,(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5209,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),(R (R Z5620 u102 102) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3331,Z6416,Z3331,Z3331⟩⟩,⟨⟨Z995,(R Z4516 u100 100),(R (R Z7641 u28 28) u88 88),Z995⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5310,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z5744 u112 112),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3615,Z6556,Z3615,Z3615⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z4700 u112 112),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2199,Z5419,Z2199,Z2199⟩,⟨(R Z2997 u106 106),(R Z5990 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨Z3852,(R (R Z6743 u68 68) u71 71),Z3852,Z3852⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38077 ok38077)
