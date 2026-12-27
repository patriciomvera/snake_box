import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 9371900864724097204300) (lf 7583703087) (lf 7583703087)) (node (lf 7449698375) (lf 82472767504396) (lf 7449698375) (lf 7449698375)) (lf 132507057873069)) (node (node (lf 13624500363) (lf 98966515908636) (lf 13624500363) (lf 13624500363)) (node (lf 135801968320663) (lf 698140415144149006) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 108861718052886) (lf 65426780905495) (lf 65426780905495)) (lf 1085498367919587536)) (node (node (lf 954848892909928580) (lf 117659958689846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058205) (lf 1130537658029604902) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 130855843250256) (lf 16980386013) (lf 16980386013)) (lf 140204310421719)) (node (node (lf 126455515504774) (lf 117661166649416) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535120437257) (lf 1130537662861443182) (lf 44535120437257) (lf 44535120437257)) (lf 7986864231) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 1130480481410842632) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 6789077437138304417806) (lf 62128917192781) (lf 62128917192781)) (lf 8855504637150434525356)) (node (node (lf 774704907278172292) (lf 7822320292945868685340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297269) (lf 1130534357884059662) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711868629) (lf 8560118009296671146032) (lf 16711868629) (lf 16711868629)) (lf 68727597867093)) (node (node (lf 3825377289) (lf 131955623329876) (lf 3825377289) (lf 3825377289)) (node (lf 17114325175) (lf 1130538758212337712) (lf 17114325175) (lf 17114325175)) (lf 17114587351) (lf 66528306077753)) (node (node (lf 90673421238059478307651596) (lf 139652204838996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490495625) (lf 78074452492296) (lf 13490495625) (lf 13490495625)) (lf 9076870068535266164902) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 1130517864806744072) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718215763) (lf 107761669537806) (lf 7718215763) (lf 7718215763)) (lf 140203907735783)) (node (node (lf 5435940877) (lf 95669054717996) (lf 5435940877) (lf 5435940877)) (node (lf 94905178124558540946620442) (lf 1044920335634071572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 8781541992974418231352) (lf 778323) (lf 778323)) (lf 136905641205941)) (node (node (lf 85837127663780156267462668) (lf 109962706092076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565911115726917) (lf 1130534361507938372) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1925349) (lf 2072827)) (node (node (lf 8707709976289488437388) (lf 8855337970971087274030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 96766150443016) (lf 59928820162629) (lf 59928820162629)) (lf 136905372803301) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 1130500272888872972) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 134150351650836) (lf 14295916741) (lf 14295916741)) (lf 62129722695729)) (node (node (lf 12013707411) (lf 116559910174766) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 16845553686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 135252279214136) (lf 2056403) (lf 2056403)) (lf 69827109511255)) (node (node (lf 125906229436549) (lf 138550545711156) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 1130533262801600592) (lf 118210990497927) (lf 118210990497927)) (lf 6778560549) (lf 14093884496544902529118)) (node (node (lf 131404458762415) (lf 9150666024534118629430) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 9002947931467330224136) (lf 114912724033677) (lf 114912724033677)) (lf 9224444023324234301610) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 7583834161) (lf 9372081013107238862932) (lf 7583834161) (lf 7583834161)) (node (lf 12322848423588385046542) (lf 96766418878476) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 139104396091621)) (node (node (lf 5167489029) (lf 136349911810076) (lf 5167489029) (lf 5167489029)) (node (lf 9076626847213796245654) (lf 1130494775464869902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 130851950936086) (lf 16577650899) (lf 16577650899)) (lf 1085498367650955440)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 882802294390292528) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 135255768875116) (lf 14832803997) (lf 14832803997)) (lf 140204310192311)) (node (node (lf 3020251147) (lf 138551887888456) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 16846323828) (lf 114912455614661) (lf 114912455614661)) (lf 7986798631) (lf 3522833))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 1130484879457419272) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 91268994875406) (lf 6510223433) (lf 6510223433)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 1474612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1116998273120780468) (lf 10403037198) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101239497) (lf 108863462883376) (lf 15101239497) (lf 15101239497)) (lf 112434676557187077582389332)) (node (node (lf 153935386148872) (lf 131955757547606) (lf 153935386148872) (lf 153935386148872)) (node (lf 11806208975238779568176) (lf 1130511270958104632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1585320401457348688) (lf 16712130805)) (node (node (lf 130303739125925) (lf 131956428636256) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012041) (lf 8559955857719852957704) (lf 15638012041) (lf 15638012041)) (lf 62129454227529) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447573) (lf 1071941932593037320) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 127552879132686) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 3288440841) (lf 109962706092076) (lf 3288440841) (lf 3288440841)) (node (lf 1548443) (lf 16845537300) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 8707800052675719594040) (lf 614427) (lf 614427)) (lf 139104664330421)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565911115702276) (lf 936857584546742342) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1990891) (lf 2072701)) (node (node (lf 61026184060943) (lf 7822284277342989189172) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 8560117987306438590472) (lf 59928551661581) (lf 59928551661581)) (lf 1117024664621465828) (lf 3359035))) (node (node (node (lf 9195012228) (lf 3441021) (lf 9195012228) (lf 9195012228)) (node (lf 65424633159703) (lf 1130512367516958732) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 96767089967126) (lf 16443416773) (lf 16443416773)) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 138550143057966) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 16845668388) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 8560226106682844512324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69826975260727)) (node (node (lf 125356406513796) (lf 117659958689846) (lf 125356406513796) (lf 125356406513796)) (node (lf 117661167575174) (lf 1130538760359821392) (lf 117661167575174) (lf 117661167575174)) (lf 15638241445) (lf 1148555360443678910)) (node (node (lf 131403384938639) (lf 9298113881832055013440) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 127552476479496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68726792478797) (lf 3293511)))) (node (node (node (node (lf 80273610948740) (lf 3473755) (lf 80273610948740) (lf 80273610948740)) (node (lf 132504104607919) (lf 9372063014101892137072) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510223437) (lf 8560117989505461846028) (lf 6510223437) (lf 6510223437)) (lf 139104396091565)) (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 891797947900542990) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 108862657576996) (lf 14430036119) (lf 14430036119)) (lf 16443662547)) (node (node (lf 100065692762246) (lf 138551351017536) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523358271) (lf 936845489918836784) (lf 8523358271) (lf 8523358271)) (lf 6510338135) (lf 9372063017957968232630)) (node (node (lf 11745452171) (lf 123158993305676) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 6789032397843495747592) (lf 128107132035271) (lf 128107132035271)) (lf 15638257863) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1130500272620437512) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 7231952417295469838350) (lf 132505178579145) (lf 132505178579145)) (lf 8523735147)) (node (node (lf 95667109314694) (lf 1671244) (lf 95667109314694) (lf 95667109314694)) (node (lf 516157) (lf 1130494775867523092) (lf 516157) (lf 516157)) (node (lf 123159665344712) (lf 7305793459875714990136) (lf 123159665344712) (lf 123159665344712)) (lf 136905641320629)) (node (node (lf 221195) (lf 138554572243056) (lf 221195) (lf 221195)) (node (lf 1441187618913452080) (lf 1130537659237564472) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 193520556802128) (lf 16712114409)) (node (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 876619) (lf 7231799291609604079624) (lf 876619) (lf 876619)) (lf 13282196226605860044900) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3162487) (lf 11208302727) (lf 11208302727)) (node (lf 103915996881045) (lf 10402988040) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 7674521155976508391444) (lf 1744981) (lf 1744981)) (lf 1144046262788341934)) (node (node (lf 1225005487863463944) (lf 136350985551916) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1564827) (lf 936833944711200790) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635)) (lf 9298276040563618382004)) (node (node (lf 15033958556) (lf 116559910174766) (lf 15033958556) (lf 15033958556)) (node (lf 1026937276964864197) (lf 1071965573368102982) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852597349) (lf 139104664527069)) (node (node (lf 91277957943850287122137102) (lf 9150485879449511854132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 7674728314962298044424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1117024664621449416) (lf 3375425))) (node (node (node (lf 13422895238) (lf 3359103) (lf 13422895238) (lf 13422895238)) (node (lf 105015777091751) (lf 1130533258238197772) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 8707691947592964833302) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 131953475846196) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 1130511269750145062) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693)) (lf 140204444672243)) (node (node (lf 1324114368627269638) (lf 109964048269376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1646665) (lf 1130534363923857512) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3162371)) (node (node (lf 8781442908838841073806) (lf 9372062987713613070400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 6493893502061884063756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727060930605) (lf 3391821)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 1080969475564880044) (lf 96767426125872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096337) (lf 114358605185036) (lf 7584096337) (lf 7584096337)) (lf 130307497500845)) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (node (lf 66524816023605) (lf 1044920335231418382) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 9224480056519836713138)) (node (node (lf 117659959222406) (lf 117661435084876) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575607) (lf 1130533260654116912) (lf 12953575607) (lf 12953575607)) (lf 8523604055) (lf 2039929)) (node (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 5534662808028219293704) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 891797947497889800) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 8781478919489890746382) (lf 131955422757064) (lf 131955422757064)) (lf 8523735087)) (node (node (lf 11678113926) (lf 1966192) (lf 11678113926) (lf 11678113926)) (node (lf 516147) (lf 1130511268542185492) (lf 516147) (lf 516147)) (node (lf 136354475966664) (lf 9002893914660080746552) (lf 136354475966664) (lf 136354475966664)) (lf 139104933028069)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 936856485035114564) (lf 869299194305118384) (lf 869299194305118384)) (lf 843877) (lf 1121531563521933496)) (node (node (lf 8707709976289488486564) (lf 7527172396562072010796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (lf 13282196226605860028488) (lf 3522863))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 698139315498287116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 101165002326036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 62129856946257)) (node (node (lf 1225023082331209736) (lf 100067235512366) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 127555697705016) (lf 1827019) (lf 1827019)) (lf 2023543)) (node (node (lf 1315106069726666756) (lf 109963242962996) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026937276964839556) (lf 13288824902) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315693637) (lf 1139548160517701820)) (node (node (lf 105015240155303) (lf 9150485880549023481910) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 7674737322161552801800) (lf 130305886871749) (lf 130305886871749)) (lf 15906726059) (lf 3547567))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 10403020812) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 101165136543766) (lf 47834326425623) (lf 47834326425623)) (lf 132507057856721)) (node (node (lf 99516339626117) (lf 105565330604086) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 1130517866820010022) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 127556637229126) (lf 8389369933) (lf 8389369933)) (lf 140204444672215)) (node (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1130534364192292972) (lf 57729796874311) (lf 57729796874311)) (lf 7449944167) (lf 3293443)) (node (node (lf 1450033) (lf 9372026963314640552008) (lf 1450033) (lf 1450033)) (node (lf 7449747527) (lf 5534689831825006821388) (lf 7449747527) (lf 7449747527)) (lf 110016382146554406048989228) (lf 3539279))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3539285) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362477613) (lf 9150666041026793046100) (lf 4362477613) (lf 4362477613)) (node (lf 7449862215) (lf 6789140486433576091660) (lf 7449862215) (lf 7449862215)) (lf 139104127639757)) (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 1130485979371716622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 8560226081394077073430) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1085498367919587504)) (node (node (lf 954862087519248530) (lf 131953610063926) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091061) (lf 1130538757541249062) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 134154378182736) (lf 15101304989) (lf 15101304989)) (lf 140204310421687)) (node (node (lf 126456052375686) (lf 123158724870216) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 1130538762373087342) (lf 57729259970569) (lf 57729259970569)) (lf 7449927751) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 7717953587) (lf 698136016694919176) (lf 7717953587) (lf 7717953587)) (node (lf 6510223437) (lf 9002686725987477143566) (lf 6510223437) (lf 6510223437)) (lf 9298240007368015970476)) (node (node (lf 918820095354028164) (lf 9298077833243826683932) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136902151184567) (lf 1130537656418992142) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101255881) (lf 8707691961886615994416) (lf 15101255881) (lf 15101255881)) (lf 68727597867061)) (node (node (lf 153933104447496) (lf 136353669906516) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325167) (lf 11812429872) (lf 17114325167) (lf 17114325167)) (lf 139653010940118) (lf 1693419988264583224)) (node (node (lf 97318390292645) (lf 123159664394326) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 6789068426640514777096) (lf 128106595131529) (lf 128106595131529)) (lf 1908841) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 99517816152213) (lf 1044920334828765192) (lf 99517816152213) (lf 99517816152213)) (node (lf 12470512451469814947858) (lf 108861181181966) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 132507192058031)) (node (node (lf 3288457225) (lf 98967589650476) (lf 3288457225) (lf 3288457225)) (node (lf 1564861) (lf 1130531059751780372) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 9076689898154307928120) (lf 778315) (lf 778315)) (lf 136905641074869)) (node (node (lf 10537312397) (lf 116559775957036) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918762827780) (lf 1130537660042870852) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1990885) (lf 2089211)) (node (node (lf 1433647) (lf 9371846805035894243374) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7231952413996934955016) (lf 44535388872717) (lf 44535388872717)) (lf 132506789388489) (lf 3522869))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 1130504670935449612) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416787) (lf 90170020102166) (lf 16443416787) (lf 16443416787)) (lf 62129722499121)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 792723704772952100) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 7674737355146901635140) (lf 1728667) (lf 1728667)) (lf 69827109511223)) (node (node (lf 98967590576260) (lf 105565330604086) (lf 98967590576260) (lf 98967590576260)) (node (lf 127007083520135) (lf 1071971070926241872) (lf 127007083520135) (lf 127007083520135)) (lf 15906709733) (lf 14093884496544902398014)) (node (node (lf 131403519221903) (lf 9372026953419035902006) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 9076734907762302648328) (lf 130306155323533) (lf 130306155323533)) (lf 1941613) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 11216124835161333678124) (lf 9150666042126304673878) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12322920488879407054862) (lf 7231952416195958210572) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 132507057823949)) (node (node (lf 3020136461) (lf 138548935098396) (lf 3020136461) (lf 3020136461)) (node (lf 9076653869361651826838) (lf 792718756098211854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 6789194542823244169252) (lf 14430134423) (lf 14430134423)) (lf 1085497268139327664)) (node (node (lf 5838921751) (lf 112163071557696) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 1130511270421233712) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 135805189939383)) (node (node (lf 11745468587) (lf 139651399532616) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 16846340214) (lf 13490512069) (lf 13490512069)) (lf 6912794663) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1130485978969063432) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 6789194530728616263694) (lf 7583965257) (lf 7583965257)) (lf 8523751535)) (node (node (lf 918828892453707908) (lf 1490998) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136351858475188) (lf 16845488142) (lf 136351858475188) (lf 136351858475188)) (node (lf 16711950549) (lf 114361021104176) (lf 16711950549) (lf 16711950549)) (lf 112434528969722038816768052)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 1130512370469748792) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 193520556818524) (lf 16712130793)) (node (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 81372987424776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66527500738633) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 1130534357481406472) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 130851414065166) (lf 16309215443) (lf 16309215443)) (lf 1144046262788374758)) (node (node (lf 5435924489) (lf 112161729380396) (lf 5435924489) (lf 5435924489)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 8781587028970692018232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 134705544077493)) (node (node (lf 15101075613) (lf 105564793733166) (lf 15101075613) (lf 15101075613)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (lf 133056612319460) (lf 14020088513050675347548)) (node (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 9002839845076273135624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1080992019110461640) (lf 3391803))) (node (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 936833944040112140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 7231952421693516349462) (lf 14295802005) (lf 14295802005)) (lf 13577312604388730732592)) (node (node (lf 3557007381) (lf 139649654702126) (lf 3557007381) (lf 3557007381)) (node (lf 4094074925) (lf 792724804284579878) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9076734940747651481668) (lf 6510321749) (lf 6510321749)) (lf 65428660084791)) (node (node (lf 1026919682631049348) (lf 123157516910646) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126457260597382) (lf 13959913552) (lf 126457260597382) (lf 126457260597382)) (lf 16443613413) (lf 1148555360443547838)) (node (node (lf 131404458745999) (lf 9150548936441364922432) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 130851011411976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68726792478765) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 132504104607917) (lf 85221681618958) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965261) (lf 8707691942095406694412) (lf 7583965261) (lf 7583965261)) (lf 132507057627309)) (node (node (lf 95118293049483) (lf 109961632350236) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362543159) (lf 1130512367651176462) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 114360215797796) (lf 16577650839) (lf 16577650839)) (lf 16443662515)) (node (node (lf 117657878806662) (lf 139650862661696) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309039) (lf 1130517867491098672) (lf 4228309039) (lf 4228309039)) (lf 794719) (lf 9150697582724241866934)) (node (node (lf 15772016811) (lf 131955086458956) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 7674476113383164837896) (lf 114912455614601) (lf 114912455614601)) (lf 15638257831) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 1130504670667014152) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 7305739393590442262542) (lf 132506252353741) (lf 132506252353741)) (lf 7449960495)) (node (node (lf 9597698182) (lf 1736788) (lf 9597698182) (lf 9597698182)) (node (lf 499763) (lf 792718756500865044) (lf 499763) (lf 499763)) (node (lf 136354475983060) (lf 7674728341350577111096) (lf 136354475983060) (lf 136354475983060)) (lf 139104664576213)) (node (node (lf 1286299) (lf 139654083887216) (lf 1286299) (lf 1286299)) (node (lf 12953575601) (lf 16845832248) (lf 12953575601) (lf 12953575601)) (lf 1843423) (lf 136905641238713)) (node (node (lf 130304812884133) (lf 139654083887216) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 7674521149379438624776) (lf 15772262603) (lf 15772262603)) (lf 13282160193960349040712) (lf 3408175))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 16845438984) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 82473304375316) (lf 64327135158341) (lf 64327135158341)) (lf 1144045712696983726)) (node (node (lf 1225023080049508360) (lf 138550008840236) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 2056383) (lf 1130517865746268182) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 8707908139066776682552) (lf 2056413) (lf 2056413)) (lf 9150688575524852891828)) (node (node (lf 1835200) (lf 139649654702126) (lf 1835200) (lf 1835200)) (node (lf 954875284611965060) (lf 1130534361642156102) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047258181) (lf 1139548161054703836)) (node (node (lf 97318524510375) (lf 7896071254737473241142) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 8560172030501967134728) (lf 114912724082885) (lf 114912724082885)) (lf 7449976939) (lf 3408193))) (node (node (node (lf 13422895236) (lf 3383707) (lf 13422895236) (lf 13422895236)) (node (lf 135802505339063) (lf 1130534357749841932) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 8781478923887937257494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192074449)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 891803996086911014) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 134153572876356) (lf 6241820749) (lf 6241820749)) (lf 136905775538391)) (node (node (lf 1324114369164140550) (lf 112163071557696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535120453701) (lf 1130537662458789992) (lf 44535120453701) (lf 44535120453701)) (lf 16443547813) (lf 3187075)) (node (node (lf 8781505959783715651726) (lf 8855355999663247949896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 6789041407241773760524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129722466349) (lf 3457357)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 131954281685166) (lf 138005084799003) (lf 131954281685166) (lf 131954281685166)) (node (lf 794705) (lf 135249326424076) (lf 794705) (lf 794705)) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 7379472334386467536924) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 1130531059349127182) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 114360350015526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007157)) (node (node (lf 1543675913) (lf 131955086458956) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 1071953478740197424) (lf 12953575599) (lf 12953575599)) (lf 1040479) (lf 66528440393833)) (node (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 6493893499862860808200) (lf 14027399365) (lf 14027399365)) (lf 16577781959) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430988) (lf 9002839848374808018958) (lf 131956429430988) (lf 131956429430988)) (lf 110621361578709332567834670)) (node (node (lf 95667109314694) (lf 2031736) (lf 95667109314694) (lf 95667109314694)) (node (lf 516139) (lf 891797948303196180) (lf 516139) (lf 516139)) (node (lf 778333) (lf 107764488110136) (lf 778333) (lf 778333)) (lf 139104933028053)) (node (node (lf 10478164980977407000588) (lf 95669054717996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1130531062973005892) (lf 1613893) (lf 1613893)) (lf 942187) (lf 2056315)) (node (node (lf 8707655931444491223180) (lf 7896026214343152943150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 91268592222216) (lf 44535388921925) (lf 44535388921925)) (lf 136905372803303) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 1130485979237498892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 107762072190996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 62129856913489)) (node (node (lf 1543675923) (lf 105564793733166) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 1130537656955863062) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 8781713129760258621496) (lf 2056415) (lf 2056415)) (lf 69827109511283)) (node (node (lf 1315106070263537668) (lf 112162266251316) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1630279) (lf 16845946950) (lf 1630279) (lf 1630279)) (lf 7315693605) (lf 9335178535360133824700)) (node (node (lf 97318524477583) (lf 9298059833138968330294) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 8560181037701221892104) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819) (lf 3178821))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 16845471756) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 7674728322658879438870) (lf 65426781003799) (lf 65426781003799)) (lf 132507057856689)) (node (node (lf 117108525670533) (lf 109963377180726) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 1130531060959739942) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 9076843033735778336848) (lf 6241755165) (lf 6241755165)) (lf 140204444672183)) (node (node (lf 127005875298439) (lf 136352327729216) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453641) (lf 1130537662727225452) (lf 44535120453641) (lf 44535120453641)) (lf 7986815079) (lf 3350935)) (node (node (lf 3288719405) (lf 9372081006510169096264) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 6789068428839538032652) (lf 5436399631) (lf 5436399631)) (lf 110016824868412175078228012) (lf 3162451))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 9298239993616737894484) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449665551) (lf 6789194529629104635916) (lf 7449665551) (lf 7449665551)) (lf 139104127639725)) (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 738675560569667598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 114359276273686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8892402629997261095088)) (node (node (lf 954862087049461892) (lf 136351656640566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12684992669) (lf 16845684774) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 135253889826896) (lf 14832804045) (lf 14832804045)) (lf 140204310323415)) (node (node (lf 1035927981531652230) (lf 131954818023496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 16846274670) (lf 57729796874249) (lf 57729796874249)) (lf 7449927719) (lf 3408145))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1130481580922486792) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 82472901722126) (lf 7583965261) (lf 7583965261)) (lf 9298226494919463764140)) (node (node (lf 918828891447050372) (lf 1409068) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184565) (lf 1130538755930636302) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950551) (lf 9076626843361478115376) (lf 16711950551) (lf 16711950551)) (lf 66528305913909)) (node (node (lf 153935386165268) (lf 138552693194836) (lf 153935386165268) (lf 153935386165268)) (node (lf 1581121) (lf 16845766704) (lf 1581121) (lf 1581121)) (lf 1843297) (lf 1693419988130267192)) (node (node (lf 130304007577771) (lf 136353804124246) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077641) (lf 7231790284410349322248) (lf 15638077641) (lf 15638077641)) (lf 66528037642343) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 1130531058946473992) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 8781587005880947834894) (lf 14430150867) (lf 14430150867)) (lf 140203907735727)) (node (node (lf 5435940873) (lf 100067101294636) (lf 5435940873) (lf 5435940873)) (node (lf 1548467) (lf 1130533258775068692) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 108863999754296) (lf 778267) (lf 778267)) (lf 139104664461525)) (node (node (lf 12684861581) (lf 131952938975276) (lf 12684861581) (lf 12684861581)) (node (lf 11953940561512800755716) (lf 1130538759554515012) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1925351) (lf 2056435)) (node (node (lf 26941189316623) (lf 7084369478396991160372) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 7305739390291907379208) (lf 59928820162573) (lf 59928820162573)) (lf 136905372803273) (lf 3359031))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 65424767508519) (lf 882790748511567884) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 91269531746326) (lf 117112149942421) (lf 117112149942421)) (lf 62129454063665)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 882795697320525860) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 8560181070686570725444) (lf 2056395) (lf 2056395)) (lf 66528440148023)) (node (node (lf 125356406571173) (lf 109963377180726) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023044231) (lf 1130534362313244752) (lf 127008023044231) (lf 127008023044231)) (lf 16443580645) (lf 14093884496544365527102)) (node (node (lf 96218744414351) (lf 7822338327135587500096) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 114358336749576) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930667) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 9372026971011221946454) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407022094) (lf 7305739392490930634764) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 132507057823917)) (node (node (lf 5167620109) (lf 139648446742556) (lf 5167620109) (lf 5167620109)) (node (lf 9076653868811560468630) (lf 882790748645785614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 8707691955289546227748) (lf 14967038151) (lf 14967038151)) (lf 7986913395)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 891809493645049904) (lf 4362592311) (lf 4362592311)) (lf 14832738461) (lf 9372063017957968363734)) (node (node (lf 11611234443) (lf 116561923440716) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 5239505895649074839560) (lf 128106595147973) (lf 128106595147973)) (lf 16040927463) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 1130494775062216712) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 7674638246268285353998) (lf 7584096337) (lf 7584096337)) (lf 69826572574767)) (node (node (lf 1171471) (lf 1572928) (lf 1171471) (lf 1171471)) (node (lf 136352328261814) (lf 1130485979774369812) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711852233) (lf 130853695766576) (lf 16711852233) (lf 16711852233)) (lf 139104933028083)) (node (node (lf 237595) (lf 139652339056726) (lf 237595) (lf 237595)) (node (lf 1441187619047702576) (lf 1130533261190987832) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1585320401457348688) (lf 136905775456441)) (node (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 6493929528659879837704) (lf 1663051) (lf 1663051)) (lf 66528037642313) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3195253) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 1130537656016338952) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 1080995317913796782)) (node (node (lf 5436219405) (lf 116559775957036) (lf 5436219405) (lf 5436219405)) (node (lf 1564851) (lf 1130500273559961622) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 9002947957855609290808) (lf 1827037) (lf 1827037)) (lf 9298276040563618513108)) (node (node (lf 1573020) (lf 109962840309806) (lf 1573020) (lf 1573020)) (node (lf 125907840344261) (lf 1044943975603830854) (lf 125907840344261) (lf 125907840344261)) (lf 1876069) (lf 14020088513050675216444)) (node (node (lf 91277957880799342247591950) (lf 9298023803242437673012) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 101164197019656) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1117020816129425608) (lf 3473723))) (node (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 1130517865075179532) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416725) (lf 7305739397988488773654) (lf 16443416725) (lf 16443416725)) (lf 132507192107241)) (node (node (lf 5704491029) (lf 100067638165556) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 1130500274633703462) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741)) (lf 69826975031351)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 16846028880) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676933) (lf 1148555359906676926)) (node (node (lf 7010555477762724118670) (lf 9371909865326282195008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 134149546344456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722662957) (lf 3457353)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 105564995961004) (lf 137998641618964) (lf 105564995961004) (lf 105564995961004)) (node (lf 663629) (lf 9076626823570268815372) (lf 663629) (lf 663629)) (lf 139104127590605)) (node (node (lf 112710479093899) (lf 112160655638556) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639543) (lf 936833944174329870) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 96768163708966) (lf 118211661586583) (lf 118211661586583)) (lf 16577880275)) (node (node (lf 117659959222418) (lf 136352864600136) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341879) (lf 1044931880975925296) (lf 8523341879) (lf 8523341879)) (lf 8523620447) (lf 9372063017957162926262)) (node (node (lf 1053937981860438154) (lf 136353133035596) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15638012103) (lf 8707493781512778776584) (lf 15638012103) (lf 15638012103)) (lf 16577847527) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 882790748243132424) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 7674674275065304383502) (lf 132506252353737) (lf 132506252353737)) (lf 8523735143)) (node (node (lf 95667109314694) (lf 1753174) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 1130500273425743892) (lf 499755) (lf 499755)) (node (lf 136353804878024) (lf 8560172056890246201400) (lf 136353804878024) (lf 136353804878024)) (lf 139104664576181)) (node (node (lf 1269907) (lf 138555109113976) (lf 1269907) (lf 1269907)) (node (lf 12953559217) (lf 891820488761327684) (lf 12953559217) (lf 12953559217)) (lf 1843421) (lf 16712114361)) (node (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8559964864919107715080) (lf 13758980235) (lf 13758980235)) (lf 13282196222757368004680) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 698136016963354636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 96766955749396) (lf 64327135043605) (lf 64327135043605)) (lf 1974385)) (node (node (lf 1225023082331226124) (lf 139649520484396) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 8781695115361749106744) (lf 1810587) (lf 1810587)) (lf 9298262528114529304756)) (node (node (lf 15033958556) (lf 100067638165556) (lf 15033958556) (lf 15033958556)) (node (lf 1026932878649892996) (lf 1130537660177088582) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047258149) (lf 1139548161054703804)) (node (node (lf 97318524510351) (lf 9150449851752004452406) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 9076680864566774104072) (lf 130306155323595) (lf 130306155323595)) (lf 16040960235) (lf 3440961))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 1130537656284774412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9002839852772854530070) (lf 1761367) (lf 1761367)) (lf 132507192074417)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 1130512369261789222) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 8560226107782356140102) (lf 8389369941) (lf 8389369941)) (lf 136905775538359)) (node (node (lf 10847144912193109417990) (lf 116561118134336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1130538761970434152) (lf 57729259987013) (lf 57729259987013)) (lf 15369543845) (lf 3195139)) (node (node (lf 8781505959783715618958) (lf 8855401035659521736776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436432455) (lf 7674485122781442850828) (lf 5436432455) (lf 5436432455)) (lf 68726792233005) (lf 3359055)))) (node (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 131954281685164) (lf 2056219) (lf 131954281685164) (lf 131954281685164)) (node (lf 925777) (lf 6789068429939049660430) (lf 925777) (lf 925777)) (lf 9298240007368016167116)) (node (node (lf 112711552835717) (lf 7379508363183486566428) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120705081) (lf 1130533258372415502) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 135251071254566) (lf 15101255893) (lf 15101255893)) (lf 68727597867123)) (node (node (lf 3825393685) (lf 138552156323916) (lf 3825393685) (lf 3825393685)) (node (lf 17114341567) (lf 1130534360165761072) (lf 17114341567) (lf 17114341567)) (lf 15101321431) (lf 66528440393785)) (node (node (lf 59926672416781) (lf 131955623329876) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 6789041405042750504968) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927) (lf 3227941))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593222676) (lf 936823494652682248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430984) (lf 9076626824669780443150) (lf 131956429430984) (lf 131956429430984)) (lf 140203907735787)) (node (node (lf 1006739465) (lf 2064508) (lf 1006739465) (lf 1006739465)) (node (lf 516123) (lf 1130512368053829652) (lf 516123) (lf 516123)) (node (lf 761939) (lf 7674737348549831868472) (lf 761939) (lf 761939)) (lf 139104933028021)) (node (node (lf 10478164998020038606868) (lf 100067101294636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 1130533261996294212) (lf 46734412161093) (lf 46734412161093)) (lf 1594336947366314084) (lf 1024123)) (node (node (lf 8707709976289488486540) (lf 9371765740242601426990) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 6789194527430081380360) (lf 59928551710789) (lf 59928551710789)) (lf 132506789404873) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 1130494775330652172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 114359142055956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 62129856913457)) (node (node (lf 5570224147) (lf 109962840309806) (lf 5570224147) (lf 5570224147)) (node (lf 2056363) (lf 1130538756467507222) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 9003074058645175894072) (lf 1826971) (lf 1826971)) (lf 66528440377431)) (node (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 1044949473161969744) (lf 5839069255) (lf 5839069255)) (lf 7852564549) (lf 2089087)) (node (node (lf 131403519221927) (lf 9371846809433940754486) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 108860778528776) (lf 130305886871693) (lf 130305886871693)) (lf 16040943787) (lf 3195205))) (node (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 698139315632504846) (lf 135801968418967) (lf 135801968418967)) (node (lf 65427317907527) (lf 8560172038198548529174) (lf 65427317907527) (lf 65427317907527)) (lf 132507057660081)) (node (node (lf 117110136348821) (lf 112162400469046) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123837) (lf 1130533259983028262) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 127557308317776) (lf 8389369885) (lf 8389369885)) (lf 136905775440055)) (node (node (lf 100067236438150) (lf 112163608428616) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259986953) (lf 15838961772) (lf 57729259986953) (lf 57729259986953)) (lf 7047274567) (lf 3416479)) (node (node (lf 62125695688749) (lf 9150539935839179931724) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376005647) (lf 81373255860236) (lf 6376005647) (lf 6376005647)) (lf 139104396091627) (lf 3375445))))) (node (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 7583703085) (lf 9372062998708729348180) (lf 7583703085) (lf 7583703085)) (node (lf 12322920488879407054918) (lf 7674638245168773726220) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 130307900154029)) (node (node (lf 3020005387) (lf 131951865233436) (lf 3020005387) (lf 3020005387)) (node (lf 9076653869361651925142) (lf 747682759824424974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134471) (lf 127553416003606) (lf 14430134471) (lf 14430134471)) (lf 1085498367919390896)) (node (node (lf 954862087519248516) (lf 138550679928886) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091053) (lf 1130504673351368752) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 135255500439656) (lf 16980353237) (lf 16980353237)) (lf 140204310323383)) (node (node (lf 3154485291) (lf 136352864600136) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077006856) (lf 1130538762775740532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7986798663) (lf 3457297))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 698139315229851656) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 90169483231246) (lf 62128917192777) (lf 62128917192777)) (lf 9298240007367613317292)) (node (node (lf 918828892453707914) (lf 1425454) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105565532897460) (lf 9529679886) (lf 105565532897460) (lf 105565532897460)) (node (lf 16711868617) (lf 101166881374256) (lf 16711868617) (lf 16711868617)) (lf 68727329169461)) (node (node (lf 153935386165256) (lf 139652204838996) (lf 153935386165256) (lf 153935386165256)) (node (lf 11806208975238779568176) (lf 882806692436803640) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1585320401457348688) (lf 136905775554793)) (node (node (lf 95119232770189) (lf 139652339056726) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 7674512142180183867400) (lf 14027399305) (lf 14027399305)) (lf 66528037642341) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447589) (lf 1130533257969762312) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 114358739402766) (lf 16309199059) (lf 16309199059)) (lf 140203773485231)) (node (node (lf 5436219407) (lf 105564659515436) (lf 5436219407) (lf 5436219407)) (node (lf 1548459) (lf 1130538756333289492) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 8560226100085774745656) (lf 680011) (lf 680011)) (lf 139104664461493)) (node (node (lf 14832345229) (lf 139649520484396) (lf 14832345229) (lf 14832345229)) (node (lf 11953940565910847266820) (lf 16845930564) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1990887) (lf 2056427)) (node (node (lf 61026184060967) (lf 9150404814656219037748) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468997) (lf 7674674271766769500168) (lf 59929625468997) (lf 59929625468997)) (lf 9150666052579048063176) (lf 3424567))) (node (node (node (lf 598025) (lf 3416479) (lf 598025) (lf 598025)) (node (lf 65424767508503) (lf 1130511268005314572) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482325) (lf 6789194535126662774806) (lf 16443482325) (lf 16443482325)) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 136351119769646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 891802896575283236) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 108864805060676) (lf 1663131) (lf 1663131)) (lf 69826975260759)) (node (node (lf 125355869642884) (lf 112162400469046) (lf 125355869642884) (lf 125355869642884)) (node (lf 126458200129735) (lf 1130537660848177232) (lf 126458200129735) (lf 126458200129735)) (lf 15638241477) (lf 1148555360443678942)) (node (node (lf 131403384971431) (lf 9150539929242110165056) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 9076842994153359736840) (lf 130305886822541) (lf 130305886822541)) (lf 62129722712109) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 132503030849709) (lf 9298276037806919712880) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 7674674273965792755724) (lf 1712209) (lf 1712209)) (lf 139104396091597)) (node (node (lf 5167751181) (lf 98966515908636) (lf 5167751181) (lf 5167751181)) (node (lf 1515577) (lf 1130511268139532302) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 9002839860469435924516) (lf 16577650887) (lf 16577650887)) (lf 16577896691)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 1130512369932877872) (lf 4362592303) (lf 4362592303)) (lf 16980353181) (lf 9372063017957968363702)) (node (node (lf 15772000427) (lf 117661435084876) (lf 15772000427) (lf 15772000427)) (node (lf 14027399367) (lf 6493884492663606050824) (lf 14027399367) (lf 14027399367)) (lf 16577798375) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177462849682) (lf 792718755695558664) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556937) (lf 96766553096206) (lf 123709085556937) (lf 123709085556937)) (lf 7584210991)) (node (node (lf 385039) (lf 1638472) (lf 385039) (lf 385039)) (node (lf 136352328261812) (lf 747682760227078164) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711950537) (lf 135251742343216) (lf 16711950537) (lf 16711950537)) (lf 136905641320661)) (node (node (lf 221203) (lf 136355548954736) (lf 221203) (lf 221203)) (node (lf 1441187619047669808) (lf 1130534360702631992) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 193520556818512) (lf 16712130745)) (node (node (lf 103915728511117) (lf 136355548954736) (lf 103915728511117) (lf 103915728511117)) (node (lf 630859) (lf 6789077433839769534472) (lf 630859) (lf 630859)) (lf 108807751488355205487820872) (lf 3457325))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 1130538755527983112) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639890) (lf 7231799298206673846292) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1144046262788374702)) (node (node (lf 5436219401) (lf 131952938975276) (lf 5436219401) (lf 5436219401)) (node (lf 1564843) (lf 882790749182656534) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 9076734934150581715000) (lf 1810643) (lf 1810643)) (lf 9298276040563618513076)) (node (node (lf 1835164) (lf 112161863598126) (lf 1835164) (lf 1835164)) (node (lf 125908377247941) (lf 1130531063107223622) (lf 125908377247941) (lf 125908377247941)) (lf 7315726437) (lf 14020088513050138345532)) (node (node (lf 91277957943850287122169870) (lf 7822320306140008218676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 7305793433487435923464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1117024664621465800) (lf 3350935))) (node (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 1130531059214909452) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 7674674279463350894614) (lf 121510330671253) (lf 121510330671253)) (lf 132507192107217)) (node (node (lf 5704687637) (lf 105565196386356) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 1130504672680280102) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 9076843027138708570180) (lf 8389402717) (lf 8389402717)) (lf 113038991888536552793096246)) (node (node (lf 1324087980348203014) (lf 136351656640566) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 126458200121478) (lf 1130533264412213352) (lf 126458200121478) (lf 126458200121478)) (lf 15906676901) (lf 9408965512754617893054)) (node (node (lf 8781505959783715651750) (lf 9298276011418640646208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 135249057988616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727060930637) (lf 3375437)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 131953275027628) (lf 137999849668635) (lf 131953275027628) (lf 131953275027628)) (node (lf 663625) (lf 101164465455116) (lf 663625) (lf 663625)) (lf 139104127590573)) (node (node (lf 112711552835723) (lf 116558702215196) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543157) (lf 1130517865209397262) (lf 4362543157) (lf 4362543157)) (node (lf 122609976533143) (lf 9002839861568947552294) (lf 122609976533143) (lf 122609976533143)) (lf 16577880243)) (node (node (lf 963870385950048390) (lf 139651399532616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 1130531061630828592) (lf 8523341871) (lf 8523341871)) (lf 778327) (lf 9372058511608756486326)) (node (node (lf 1417261) (lf 138552156323916) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 76974940848136) (lf 13490512009) (lf 13490512009)) (lf 16040911047) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 1130511267736879112) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159329734856) (lf 8560117990604973473806) (lf 123159329734856) (lf 123159329734856)) (lf 7449927727)) (node (node (lf 11678113930) (lf 1835104) (lf 11678113930) (lf 11678113930)) (node (lf 499739) (lf 882790749048438804) (lf 499739) (lf 499739)) (node (lf 136354475983048) (lf 8707746009480191049784) (lf 136354475983048) (lf 136354475983048)) (lf 134706483601589)) (node (node (lf 1269899) (lf 139654620758136) (lf 1269899) (lf 1269899)) (node (lf 12953526449) (lf 1130512371275055172) (lf 12953526449) (lf 12953526449)) (lf 1843409) (lf 16712016057)) (node (node (lf 6936768500368374268044) (lf 139654889193596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656552321162) (lf 82472499068936) (lf 128656552321162) (lf 128656552321162)) (lf 13282196226605860044872) (lf 3506479))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 1130481581190922252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 7674674278363839266836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 62129856946281)) (node (node (lf 1225023082331226120) (lf 98967723868206) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1466523) (lf 1130533258909286422) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 9003056044246666379320) (lf 1827027) (lf 1827027)) (lf 9298276040562678857908)) (node (node (lf 1315106070263595045) (lf 105565196386356) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1026937276696404100) (lf 1130538759688732742) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7852630117) (lf 1139548161054572732)) (node (node (lf 131403519221931) (lf 9371810780636921724982) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082829) (lf 107761266884616) (lf 114912724082829) (lf 114912724082829)) (lf 15906726091) (lf 3522881))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1130538755796418572) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 9076626829067826954262) (lf 65426781003847) (lf 65426781003847)) (lf 132507191877809)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 936839992360697894) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 114362497499206) (lf 6241820701) (lf 6241820701)) (lf 140204444672231)) (node (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (lf 1892455) (lf 3219847)) (node (node (lf 8781505959233624260750) (lf 9150666034429723279432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376005703) (lf 78074720927756) (lf 6376005703) (lf 6376005703)) (lf 110016824881924623630630988) (lf 3457359)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 698134917183275016) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 6493929531958414721038) (lf 5436448841) (lf 5436448841)) (lf 9298240007368016167084)) (node (node (lf 112711552966797) (lf 7527172387765978988572) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719541) (lf 1071941932995690510) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 7674674293757002055728) (lf 14430150857) (lf 14430150857)) (lf 68727329415253)) (node (node (lf 3825393673) (lf 139651667968076) (lf 3825393673) (lf 3825393673)) (node (lf 12819292335) (lf 1130537658700693552) (lf 12819292335) (lf 12819292335)) (lf 17114603743) (lf 66528440295481)) (node (node (lf 59926403915789) (lf 138552693194836) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 7674485120582419595272) (lf 15638012101) (lf 15638012101)) (lf 15503777959) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740197) (lf 936833943771676680) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 101164599672846) (lf 5839167571) (lf 5839167571)) (lf 132507192090799)) (node (node (lf 3288457229) (lf 2080894) (lf 3288457229) (lf 3288457229)) (node (lf 417835) (lf 936833944576983060) (lf 417835) (lf 417835)) (node (lf 761931) (lf 8560181064089500958776) (lf 761931) (lf 761931)) (lf 136905641205973)) (node (node (lf 10478164998020038606860) (lf 105564659515436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412128261) (lf 1071964473856475204) (lf 46734412128261) (lf 46734412128261)) (lf 1892581) (lf 1040507)) (node (node (lf 8707709974640019669132) (lf 7527172397661583638574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 7674638242969750470664) (lf 51132727140421) (lf 51132727140421)) (lf 136904835915977) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 792718755963994124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 127553281785876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 62129722695761)) (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 10403102742) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 134152767569976) (lf 1728715) (lf 1728715)) (lf 66528440377399)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 1130531063778312272) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7852564517) (lf 69826975227999)) (node (node (lf 105015240155279) (lf 8855401025763917086774) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 8560226073697495678984) (lf 130306155323589) (lf 130306155323589)) (lf 15772246187) (lf 3227973))) (node (node (node (lf 13624270987) (lf 94568469331996) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 675618011243266062) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 107762206408726) (lf 65427317907479) (lf 65427317907479)) (lf 132506789224625)) (node (node (lf 810733704834072708) (lf 116560447045686) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 1130534359494672422) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 129756331606096) (lf 15101305037) (lf 15101305037)) (lf 136905775308983)) (node (node (lf 126456052433063) (lf 116561655005256) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729796874309) (lf 16846258284) (lf 57729796874309) (lf 57729796874309)) (lf 7047274535) (lf 3449251)) (node (node (lf 4362477615) (lf 9298113888429124780108) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 8707538819708075819020) (lf 7449747471) (lf 7449747471)) (lf 132507057873101) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p24688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c619b821c9cdf1a3c3864e6d8a921932735c2631c6139a6015806a873316441cc836a90ab1bbc42a87aa9ccf1bfc1444e6588da12e2731c02b00d139862a0864c9cbf00a40344e5d8aca173272dc2c703d93966014806a9caf098c0b94e4b806a392a72ac24f08da1b4a729c24904820b82728c5d30bf1393e0a1814c9c1716441ca8e0a9c9b09a41458e311c37386c3f44e4b87ce0d520d2c1430062028a03ec1d5034a01f40ca4e498de2152a723c66d1c7921563e78854904f218c413853c90a32184428438d8b220e34722c5670b99390e0208de18b123782720c5d50c4138fe00d83469c7b17543264e3b8cda16343264e3984c2045a71bc19305c138d62c4826902e538ce2c8839506d538a601c8e289c63162c0b94e2f8b263672716c867103214a2715c5671c530e7c1ab4e27838602ea055c143006202aa712c68d0ddd20de41b87aa9c4700142b8846906ad38860a18005001a11ac0804e1f88da093c0824e1d8e221c4c2ca8db09c3720543d44e1989b20fa270bc1b107ce029270ac5490ca5384e2da87e5105d38460e381709c1f15243664d6d80be35b26f3c0310286379a702c2691c0920de3e788370b610a2e2c3848106bd0a2614482cd051538362b287310b991cce2b287330b99382e248836c9c13002400281109c0f00140894e058afe011c0b94e03875201c212fc05906d5096e12f82c504b5354e02f8d528233123c1b341158232003408a4e018df6366a36bc03302c51b4606f80fe8c4f1b5c2a186d08c47189c2a086229bff10bc27f83f28f5f1cf427c808f1b6a17d40d0886b10921eba4f4c6a30d4a27a26fec57d0b6937ee0c381ce88cb11942744df980ee02826fbc68f0d9d37d62b886ce84e709cc13782e09be70c7c1414df181be044a622c41d188937be6638ccb0cae3322622c0af0c5e311268cc1cf0e7e346200fc01f033e05626f6c0df020937ae07e8258816301dc058471580ee0292388c7110a8e1c521e8c31b07a11f1e135887510ba1f1a6f4c1b9038206340514de780ee028a6f2c1370266028a223c4470d312136431884c9bc701dc0594de184ca05ca427c04b06bd2106420884e9bbf089417048538b32152a3dec8530f7937762d98ddb82e221c6327882e8ffb21c443987fc9bb30e141bc8a3a9baf062c0f64dd590d2200642e88009a2b1cf468a4dd38742374601783569b9f152c3a2869509d121962c685c886530c3c194477d90ca1df440c852a90b721a4391877f8efe216a6e6c4ef0e95372e3cc87e590c21f926e4c26512c9371e027806a8d231d143484dc58aa60dfc1a246918d2213a26e1c2330aaa008c0ad4dc18d921d5a055c0df0201029e0538007015536fe282834b07d536f63a185210e121daa6ddc5c508621a2a6dcc6c50d66152a6dbc73f0dc21d826dac2f30bea1d3a3acc743063a147c3b5859505fa14043ac8db38baa040a6d8c51f1b590f460c5820d03e50f361e684bf07a136be27585269b5b1d0c18e876c820f142c3ac41038e821d5c3ac868f0ad6152a039c1030012041a038c073000a01c26d5c03906a51dde007800d01651dd600187770ee9176e2ed83b69b4701746d14da98e861bc43b584d70d31369e29687651b4b344440b478f90ba1e3a6d1c4991ac1368632e85790b6d367e2aa81589b3b09d40c14d9b86421da26ccc46d0965365e2c981829b2b0bec0a74d9382a6140c0a64d91845a0b826c7c50507dd363611282849b1700e4082476f8e861dba6c4c03b0021361e22284e8907f218441f4d8595422a7c2744d838f3620c26c0c57500760d523f0c8150fc135fe088800f01611e6e431879a9afb1a3c3894d7b89220e3c1b44d798b220daa6bbc491071e0db23d0c0e105c11dee3bd87a0810704dc0414d7583b2074c1704d739a920d1a03fc07f016535c62cf81ee9adf351c545474b8e7a1d2a43bc0b3001e04423fbc8770fed35b62cf836a9ad716740c14d6981c604426b3c0fb01ea00426b2c5490d9d358e0c581f29ac3166c1b74d5f9a9e14b26aec59f06dd356e22284728feb21cc3fa483d90a620f26acc68f0d991f0e27f83ea8f071e0c3e14d578a020c0c6aac7410eb11f7643187dc9aa7167c0c1480590e620126a8c79110311e063c087f68f5b219c3d64d4f9a262062404c821101135363f088150f3d352e17c8d348ed31d0c3b44d498fba218c4184d47826e02ca6a2c6a305de1d32421c8430ccd1f063e0885d10d1350e0c581ee8ba314fc38745cf8b9e14fc2e84d418a8e15243254d3f8a7e15043254d3d8b2a1c3a421c87110e6210a423c781108d34ee39f851b0c561d8269cc28d1a6f0b540fb4d35831606f23d1c7a310c21f6a699c741060e186c3ad4d1d8e7a3472698c007016534be02a80b29a5b347c1954d2b8fa61e4643387908f7f219c3df4d29887e116a693c23f1a4534961128d2383160bfc1704d21825a13f409e4d1f9a261f4a68ec4fd0e99346e2b883568ca31e64327c8610f4502e632785450ca102de05b800b0171209643d83290faf1e0c3eb47b98f061ee23b9c773104a14f268ccd190ec921de42488769a3321dc3dac8490f691ec643987b09a2f037c0084d158cce1d3c4228d1390ce2192688c87310e1343e43888730fa134363c888670f09342e20c83318a2614b2197c33105620cba298c3b307d114be29884bb0a5d) (q (ReplayFast.packedGroup 6 0x9aa7acc6e30ec5050619e81411eb20f320a0c2eb09e6024407881408ff316342e547b98f721fe27adc77f10d13d663f987949013202443c4f5790d21dfc3924f55876e13a27a9c86b0fe60f3a3c6c7910f193d4623686269e9f00dc0b14f4d80ba0da268bc0551a2d3d2e2c581709d031b4c36682251d013d26070822e9e5f3cbc170418580ae06127a3c05502251ed60f480ba8583073c3da82c09e8b147c3b54eaf80b23a6a405c4551d5d1e063c0880a9e8715d41cd8ea09b6f015c6db4f418462056a79fc5490da53cf62a38e6c9e7700cc0b34f298aea3ca278dc0371e353ce6349822e9e6f06043e7818284a700dc2b9825302d13cd601a83528eeb0e2c3ba4497892e0dba799c57500760d62798c07b0bb53cbe2ee81949e5b15242a086d29e57037c12581049e5300ec1ab448d891a121c2744f278a6e0cdc0aa4f2583963a22791c3891d4138462a98e109e4311ac6d54f1f8a6e12c21cec567073a3a8268dc0391a353a8601a8ea09c230d1c1a284f3087e0f3c3f9880a8b0b16147084f1d828637e278dc5691e33092c0b44f15846a3c5278bc56106890e462c883909e2b157c0ad4f1387661782788c5910b953c3e11282869e1b01546f14f0b80b235e2784c737074a173a1c8c39104bd3a3e2cf81808347068c170406b9d1e01aa783c66506f216ca782c4750a6e12da781c3451a9216ca780c3a9005a371a72bc0471cad132e40084ca9dff15cc0b44ee99dd220c277ec225063e0a1a77dc53f06d501be016806e9df315a40b34ef78f363bd641885b29de715840ac8d4d068d3bc62ba81689ddf0e9c0384eed8aea059a775c1ab02cd0e6602983989dd31e6c0ad4ee7837e085271cc02d00d10fce007810487db0fb426883f29c4f193c713855b001e38e2713c58b0096193c71381709cab154c73b8e54830b07a42cc81849b6f07a46db4ea59d4a3952772c8310fba10546e24d7d8b3a35f2771c6ad0a9535f61408d7c9dc30c6419c4edf8a561f2c40c4edd81be362a76dc22504a93b662ce81809daf064c2a5447188e20d6276ac5450c39324603c8194984f309c64883fb1925324664880709da716342b1866d0b913b462b185c89d9f14942594ecd87823712765c67510c93b262b2858f0e4e1722754c04f1d513b1e19082e09d8b14940a74ec38a021d4a760c52502a53afe2b6861c9d7b153c32f85ae9d77013c6f84eb98b2e0dba741c0471d053ade1cb80709d533aa40344eb5828601ca648c39719213ace27f83e881ef03dc0734eb18aa21c842da4e5580423952757c55d068d23ee08588fa8eeb11ac1ab45b985860a322dbc58f0e5a1732017c02f00a601aa036c05100d914e62c787271cdd036e0288dc080eb16e429c85b6803b036c00e80750ee93ab641785ae9a3711c468d4eab80a60da2041c3b5010534e618f8d389d5300240894ea78e6211ca752cd491ce93a7603d83db0bb535ce73a8553004a35ca746c045038a3a262bf81709ceb154c2d94e6b8e3616c270dce1b0ab539561e18dc49c9b154439085b89bb715b41aa4dc183ba36de2cc81809b6b167c1b64d7f8b220db26a2c0311d3921de2bf8e8c90e7153c73a48678afe376a430c57f1d111ebe17987ae909301546bf482d80aa21da415c04d00d120a639a8e549043012c726481f809639aa40ac73d1b69204e3a08dc08eb31d646d8413d8a3236da096c12d027904fe096813e828304b40a0413b825a04ea3b1c73f0ec51d8639f87608fb31cf46a2474d8e7a1d323a7c73d0e9d1d9639f87648f2f1f643cb47898fb21e223e6c8210f992046410881e8ef320543bc47e9902a1fa23f9c8490fe51fb642487ec8f0f21243c347cb90ce1f2a3b8c8670ee11fc643387f08ff721cc3fd47c590e61f12221c8610885000e43080028a7b20b429e480f905614f2406c8290a79132e40784ca9017204426547fb9016132a3e6c81309951f2e40684ca88871fec22142c18f9a0b023b8c7cb0581000e3b880028ef31de40014ea38b2e0d9a718c04f1cbd156e0258e30888f1d14223401f8ab6007a083c741020d35ee02e8d7a9b3b016c6ce4d7780ba35da073c13501cd1a663a286988ecf1d0c3b3476b8e861daa3b6c7430ed9052609981488bc31d1c2f047578e821d5a3aac7410ea91d4e3a087528eb71d043ad4d1d85ea34726b5c05b1ad512662cd84989c5f016c7174dbd864236f2699c50b1a653a861f083549d0f0b541678284838315fc7438172837706ec16381c09d3f195c2d74e258e36389274ec14301fe003c0504e9b8b2e0daa74cc5d50c393a5e02880689c9715b47254d25809e01a23e7c31f1a491eae3e787aa822f11d408b4e9584da0b826edcda1038e376a749c04d00d53a460348e8f800e02d2746c1c70cba3772745c02f0742371a403c4cb100e1212744c71f1bc23a1e43885b49ad70a046b54d319a6201a26bec7291af904662cd81189d0b20643ffc8670ffd11be0d8821c88cb11bc2324e738e6a39ca741c57f1cad01f62ec807c9d030c0c1704e7f88d612d242ec05f06dd201e403885d101d39f602c836e9cf7154c2bc865d0b6538b671687fe9cf30d2c2594d5d80be357273bcd491bf939d633085b29c171eac29e87cf1059369e02e8e0a8933017424c836c90c714546d3483b90c620ea739c469096938a62b3846b1c511f2643987c90581) (ReplayFast.packedGroup 6 0xfc06780a3206a028452a8197036a1f8c5098c9294ab0ee4822904a8f6b06d4050403f96fa001401887b514aa0ee401f87dd208a033c82547b5806600c40028197007e1e6c6cf80c31ff500fe01f81350fce030c3da857d06be11d46a3811314fa046c54047b59a8e2a4201fc1370086010401f87b494ab04cc05340a981522c3250cc3b907c60f9c5888dc5161104ae5be8197036a367c57140a980862df4099813701522df409981370256028c81a80a107720f9c5888197036a2c246e28ae30fc6284e3bd8d9e825715f450c8085025604cc01a80331ff22c245718a13014e065c6cf87990f3e1f943f0835f068a0ebc28b84151c21284e01a8b090afa2df41f18b111dca107473a440394be2df45098b0d1636010c52a80130805295658d903514a9100e2be8a19010a2df40958133006a00cc5848ae307f22c441f180a7032e367c3cc879f0fca1f841af840308023842509cb7d09ce137426a84e30186033c5738a131b0a2d8c8249034942715f45be81330cba284c8258de5014e004c01a8033032e2b942aa8ef6942715f402180850256006c73d8553106220bc3ee87e5068a0d7c1dc84030802379470880051bc6284a573cb7d02662d445a483e3206a40a4053801300662cd40cb8ae71cf6360c6cf504d9bca412e1f183e7167102a6009801b00322c2457183e7036a02a2824c0051a8d411e08184dd05a21daa822c553068940fe0e58a8a87130e2481f50438baa165c337864ca083357c3a7503f87be360281bc033206d40f602d8112a07700ec81650398cf6164c7f450378ade06d40b3503587c63792819c02d205940c633d85630c413c4633d85631e2140be2ca864c9e1319e4784502d835a3eca802c571200940ae3288158a05300d41f08de4a04f0b6c1648133026e028c05380330371409633f8f08a04704d409b805f002140860f180b6a03f139c09984d5026e029c050803507d140762a785b29d1f2c445b1858515ed295658883f91619288e02f8e8e943f288c50f80bd018228fa50fca1f018a29aa511ca2314aa032c54a501b826605323e4c7c9102d3fa62b185ca94bf297c7f44feb8ce61fe252fca5f202a01347f68feb14aa033454a4feb817e031c5354a5fa02a297c7f58a8b01823fb45885019815e238a7f5c04d1fd628ba80acfed202938ee2ea8e3aa02b40545918d472032031c52a5019a02a0334591501787f62a32806c2db05a2403280aca6b164602fc6a38a94a027351c6c2501196c60e0459f500f8d5a1d5a802c39b200940360f78fe294cb005400d8a64a01704cc0a74d659aca187a804c2a104b128d651c8375146935c66b88383070a2ce26b8ca3f06fe28d205dc2db05a204dc05d8d7104bd401e7f78b34a00b11a41a84fe996463fa45284ffb9a8e2a12567cab71ff6046c56750038a921892800c04b10ed3ffe021835e9ffb17544294ffb826a12440894ff98aa61554584803b15c53fae09980cb1fd62c427fbc56d07360f7c1aa46bb8d761d5a7fac2a302993fce2a286249fe3158c33c83a50b8d26e61cf87370b99226e44d808d13713fbe1c78e9a9fdb04cc7f5c537029d3fa60648a7895e70f241c183448f6b2a443da8af29fcf04dc3da4b27959e2c9c13a8e089fcb123c1434fe3826e02ea7f0cd4703d93bde77b8d9e9fbf04d409b80109027141c18188128123024409f45ff8bfe182c2a54fdd8612143c7e08d550d5a3f5a7b6c4f11ed93f6e0c881f288c7118c2594fd989da3e7a7ebc6090bfa152a363c6b50d8e152a7e9c187015e3f4a7eac5470a7e1b4a7e9c1fb062e18e468c4fd189e23f2a7acc3151eb1208e29780d50f131e244114fcf8ae2346c1ab8fcd813605227e5c2f1011604fa67ac43d07d933a66748bdf06ee33d27e4c37307022f127e3c5090d763f027e2c5d7076d3f0618487569f4f3cc42744f7b8a1e3e9a37cc6f903eb14843b541f183ea0b3c0f8481589da357c40a48758c8a3f0214cc76310ea0a62421c41310850a6614c8f7a9f87147c7e0c3230ed93efe6878762879f02141e74fbd8a0235520bfc59d02fd3eee27787d89f7311340734fb785fa35527cdcf9b10d13ed62908dac9f6715bc0b347b9839e1ee42054f7981d23de279fc56b1e7e18827d8c4f90e9d3ebe34a844e9f5b1c8c43a87629f571bec3b54fa98ae615bc3ad4f598a2a3d627d3c3091aa93e9627c8814857f1eb43df82be9f4719147004fa1857208ea7cfc3af079d0afe0d082bf04753e7635e87569c8315ac7204843862218ac28d88429f37200422d4f9982ee37ca300c60d0c02152a7cbc3111f0314647c04f9586221d8a7c1c51b1f053d8e4378f6290130bbc353874c890b202424247fd887e1b8422d87fd0ec53dce1838f729f2718b43b24f9189b20fba7c7c56d06ad3d6e27a87231eb61d327c6c3071f1714043ab47c185de1f043a64f738a023dca7c4c59902fd3e1e68887649f0b1e5c401485f8fae217a7c1c62b0ec93e0637087629eff06dc7bec56f02d13dee35287229ef31a6c12c4f77875e102a7bac05700213dce3088d549087210c3b24f718b360d9a7b7c6390ec9282e37186ed14153db6075812c8f831f0411d4f6b8eca1fdc2054f6984ba3d9e16a81b89ecb13d4350874c9ec71a8468e4e6d9c3a165473648758efe21d20a0c09102813d8623184e89ebf1bb43b14f5d8216))) (q (ReplayFast.packedGroup 6 0x13f47e54b598a962d240bc828496a31a7c4134b4d837606fc0c5821a96931bd437e854a967f0bfc107815f031606e259cc63f0c86152a431c73f10c52cd62bf901c964f0de472a4b238afa3c1a58dc37f1d492afe3618abe953315c454c4a2f862e3e4a2afc579145d0b462a882d084c7157c1314b1588223f6251ac51b1fa526e62b389b887c70f8c51a4b1180823c92586c0271de50bc601a8e1681230bc40484aa9862a2aa2542c3031509296617a8a589613009c78b4af780963d2a404c4f51011202e012880a892f165c24b4775892635f2145c0390ee90916024828a81c3091407044718ae211c2575c03b1dd92b9e17e8fbc95cb143c7e04ae380be36d2048c4fb01212b466c08e4b036d2b3e07d8148957f089407e9008956f0bd427e87911a2604b47bc8d1c955314647af4a8b8a320c443708fbf15152a7e28f83210ed52a661a8850d1f9d2a5602681f09523134c0a44a8d8a2213c42954a8b853a0cba543c52b1b4a1d8a542c6bd0ea92a060f781f300ee3dd2535c2ff1ece095a532c2e91ec9296627e813e88cb00e42328f8e94ab186c0834a49864619143b44a438dee39221f2c3d907ca13a251fc323016d18ee2e9863a81c3038479c4a3980823a22238c03908e128be2a78e9e9433163c39585cc9427042c48247b5826a04dc0954651891e1c422e5c5970c950f8e1be838316690b462bd871b0b69098e11c815a8177115411c895c8153388c1b5403f84c6070200ec3df0c39005e168801700a60e5c3da401785a202ec3da8fed009a00fc00b8b49018e2a4200bc04d155202ec00b8fed007e0144027803d0b962df40998137003a297c0638e4b0142028c1f18b39032e0ee46498553015100765be837506f22ce457b8ad10ada374c7258e8d08d629ac3d2801d157d00fe0268b0d16220fec54540179fda00fc5a68017148602ec5ae86510f6b396480a40bb807e04d409b82d107420e9c2e580bb169a2d740088651809a0fec54c45cb800a00a480a40bb81762df409981370f6a297a05dca5f06e204cc09b80a10146065c1dc8fdf009a309c2aa80a9166a405c59c40a9804e194201fc017007e0ea4528403f96fa158c01f85cb007e2df42b187f914be02a40028133026e02ec0cb80a081772df40548005002e02ec01e82d1206a392c0268a1916fa04cc09b80a1036a284a50cc4e709ba13542718b6316a20fec6c24a13942628640f487990c9e161474780c7150d286659c80c71519284e64980c715090b4600b8a5083d3009c2b081588153005c5be90151fbe00a450c80a8817728bc05d901500523f7a05dcb0d163601340f4403f96fa005c05d9015007e00a452841e9880a2a2a05dcb7d000a00fc52f40a9947228fc1fc8a48807f04cc09b80a10c26028a00bcb7d002e00fc1b88fed14aa392c52f403f94be00fc02c8de2807f2df405d9023007e0b6c16881ed0152005c1b88b7d1c9607a48088b6b07020ffc54641e996fa02ec81a40178176005c5408a5e802f005c5ac80bb026e04d40088b2300b2284a054c5911c8d005e01f81e9002a005c0548a651c522962054cb7d017607a400c801b152a02a45724a9596fa02ec1f1c133026e1ed20f4c0bb16fa297c81a81e914be2c8c1f18a130f47015c6f143e385b60b440f780b7142507a652f8b2316fa00fc2b185d50cda2a5430e861f07c606d454f8b7d07c6163433685d50c9a070c3d181e91427033c50947a396fa0f8c1dc8043019e2bdc8258f4b0f463c5a54fc0cf19252a565be8a5f017604cc09b80a30c3602822e5c5930b9519461a28d4d02b102ee5918005007e0b6c16880bb0b26194454a81f303012a560028de32029194601f80bb0b26001480a8b7d0ac617543368650817702ec002901516fa00fc2b18a9f000a40340618a86817702ec002901516fa00fc2b18a19152a2a7e2ea866d0b1a194632885d505921354823864a952b05b4002900d01862a4454a83f9153d28660029015074a286252aca5506ee0e045a44a55966a0dec59c4a198cf20f8c21c46518c3a027430f40bb807e0014719403f80c62df452f803f06e2392c05d837d070635c459a8a81000a00c456744038ca2367a095c033002100fe01f80bb94be2c5405d80050186378c54c40bb96fa033c81a8b5c81530f9c6f2403f815200fc52f80bb143204ac2018a1906b6408c01a9007167104ae52f803f017629548118035006200cc5848b3f0cba04aa52aca5f007e02a405d8a1916fa04d409b8ab71b1229546498b6316222bdc2aa8a7c956f351c58480c3151929562b68f2294332df482580051bc902ee054803f14be2df405d800500b240d450c40bb94aa02a401f80bb08072adc2018d471425100e5be82db05a2100a55bcb7d05b60b4458884039fc2410a05dca550aa602a401f82db05a207bc2018aeb16222c6c1c780bb207e2532540d03516f9100e6a380c3150e100c53ec04110ed2956054803f14aa017c16d82d11a8e07cc5114a5580be3f9c7f78a199622284e0618a948807139c26e84d509c6404a095cae5156e155459f85790b6620c43cd8dc302362c9a054c0a9000a033c0628d6e815302a452f840316fa04cc09b80cf014204ac6a68a188807379452f40a9807e297c5be801b003202a41c58e4a815340dc572403f94be100c054803f0026006c067904d16f900fe5be8133026e) (q (ReplayFast.packedGroup 6 0x43e6170826d03d909ee13d8d74a1ef143c08150f58ae61b3a60bccd1182e032c5e6406b809a01aa845c00f0012422a797c00f04563cba690cd21187d34c60268d30a1e7001c00280b2a1e314843b650ef8eee08ba876c6170d721d52875c697045d436e28d80af21b507960f2828c9b4b0c146d250e9a09601a2567c509060a02645674d6980b635a2731ce630056003408250e785fa42f618c90bc992b0bf435d423b839632520c4c2e30475021e0c480870341439601b81b6a1c7112c27450e18b36373a86fc0ef1a5143763098d6ea1b718e485d50d98a8e38521f9c00707e5435e29184e8a1ab048469450d38132052252ac30714a9403e183900ea1a30c1c17047718a0a0fc43b883ee8f6715bc30e4771869610f2135c29104d513163528d28839f073c3dc87b3098a1dc21edc50509d20f6c23950cf845a0a123b2c3110ec930268658bc11812032c65550cba19603340678b96a19b311c65580c317c9432e60c80c917c943265f28c5d218f046c64250c5801e028a3e0c6a709ea03bc3e050c38dc21c8a860c2ef16c542fe82785f8a17b0a8c19c46bb8a0e1aea85dc3af082a102a3e3c10b0f8d42e61158286a16b142c85a50b785fa1d5a85ac61521671ae43a94ee38a16041c3ab86030c2a3b8a858c5910a951f1e18a86ed0f8e2aa26b2c56b1ac942be0bb81eca15b09e40f650ab831634d4854c1b9214f00cc852c56902d13a1e11686af088d07460e98e86839b074415d81cca14715a40dd4f6788623d9a096c2ed09ee03c409650a1862a3e0a778c03b1de13e261088f88a13f1594367509d8012003403446bf8d7e152a77fc0331dfd426e019803104a9425684a84b6a133303c5e380bd186936d61888f828c8f191c6da50978aaa056a84acde300b201341d55093800a0402835c14320d5424600580050149423e18186c90a0e1d6a4bbc371161125ae4b5897689cf16542738010a11b064404a8082a11702940a45089895a10f2843c5690aca096a842c3fb195115262a485450e25420e2b5861e82c303e40b0825aa103016c0f8476590f61d9283fc5210edd322e6518c8b033e301283ec3011bca03f483547a383e61e8c0f7507b84aa41a40b35079809a378a83bc56f0c3d1b0611286c10d622d6271bc7471c6d41d618d82f706713a263a28e88a0e716640c14d8786063e72603c5051b0d2e6e72f8029001602825c7cb8f173602f40628c06a0e31a743b94f938a1a0c047c9506f9cc6397c0a445d18d1e17443664f5d8dca3d72091c267024541b634886cca0d741a479d82549f570c847d5506984aa15cc12c5067862e02bc31c851b082a0ebc3dc506584ae15bc79c506385e63d92196c311065901e603c80a0a0c31bec143505f8a0a0fa282ec42b01b11e5e0768796a0b70c7419c40d18116034282cc0cb1739415e26087ff08b541563088f7aa0a7105405780d49a5734ac195478d8f1a04a2826c4f72099402672f8029201141466928e5f00a20a327b5c51b1ed5413e41e8832a09b03b4096504b809a01440f650498dc61c8a823c1b502913f3617f823f1f993fbe18d820d0671057617f815d1fdd1bce22586f30d623d2a821c5d51c2d40fe1ba8bd8a06b0894141502982362b227e7cbc118ab315408d8c68985b30b45924fcd83520b82616ca5301862aaa5f8cfcf17812e6e5cd8bf1019630b25c7cb9b171e03045df4f6385aa06da548c5d3107a17e20d1c2ff034606ac1258a9096fb14245be4d219f9a305a686c58f0e1d1e5e17a8d210f2e3d8a52cc5ad0cd1034652c8d0d01a1408e18b8f80a03f090c1704c4b8172312a80ec2ff02ba03e412a4e91809a3a4280bc2250df60a12809c6290ed93e2618d833894d7057c535417f9f1205fc3b4501183e607b42cc900d80a2060a804c00b0145401e3e2878a9ff714645174ff99c12349259fc60d167d3fbe04c81b69bcb14246f24ead8ee63ab27f6c41701ad3f9e1868293065525ae149896a9fc30b5412e4fdf85d21d327ecc6bd15c93f4e3088a849f9f302405e8c2e9f9b02f45e64fcb8c2606ea7e0c60f020d3dbe30981b89ae3146c7b7487b9ae221ea7dfc20f03160c8c3228a491d1e16746a14fbd879232ca7c8c4cd1f213ec63a3818f05c13e9e17f815f0d82095a6d2c09f1b493e7e20b835d0811348e09a82271a453d6e3508f5a9f2703e47e64147828e027c7d34f1780b60602779c0f301f200422e2c321044a171478b8e010df63bcc31e885305093de626681489eeb1a6c3914f6786960fb26f5c3011bd5398629f8e609ebf0b5416382569e9708a434c4f3984ae0964792c03702cd3c5e11486b11b513c1e17f80fd0a1205240da825a9def089c0084ef38d821ce2776cd230452152a54ac0511529369628681488e0f1c1c6d24e8f83de3a3c0f94eeb87660ed40ca44e7832207da26ac4d509ce407c1f74ea59dae0b8274fc0331df13a3e02b81828f5f080c3d74e8984520b8272ac5430a7e1c4a70bc2ff1c2d068e17f823f0345392601a83589c8f03046044d2783160bfc00b8d27036d38ce1a583e89c2f06e4708c23f05c1379607e81489b6b19242a54da58e06152a6c4c0af082a035a6c2c08f1afb10547cf4d718fae0caa6b7c305013e06f26a6c6471e251ebe1748fa50f5e21bc15d87d7065934760198eea96fb0bfc07e809f02912d8e2f78fb096bb) (ReplayFast.packedGroup 6 0x45e4728406f8e8e0b74272874505be136c16984d30e860b648d6855307063bec5a890e10a9615dc2cb806f007a017402c805306ca28ac14681f7144a28b45278a4b04d2072c4dd89bd02ea18c43738e0a80df46b41c1837100de294a77dd1ad06fe0e0c1b88efb1c22290277dc5730ade14fc2a982d305b2097c77d803d00ba017c0298a2b145a291c5268a250afe463c52585d3039646bc52791a1050645d28d7c68d04d214f43d58174a35b2ddc858c5692161463e3a387430b2e463c8d3c6770c9545d63a287430b3645d27f2cd531fca2b8a894c01b1d992d463a38745225117de41d8b510bed44ce24991a6958f17a44134aad9e5211ac899401d8e8e1d0458c801d16251dd600d837d0afa1cec090811f142a2ab43ba8ac70e3e456c418882f0fba1f948cc90451ffe13cc21f845b075e145c26551aba2b646a66a49198a34f1d143a1859d05021c5a8d2c7450e86467a8d1c57d1d622cca8cfc59d0e193cae01b8f2a96070e0c87a8b0123422c0c16888310fba4664228919ea3431d143a1872f2335467e4058ab1049601cc0a180c914b946761ba880aa3271d143a09192a337166c247870ca333154c1c18e3e96af2d5438d8b568b0b2c4c746858516ca2d2c7578a969e8700ec16e82cb1e85465e2a7855116f62d9c1c48b54a1eb1d143a0824d0e6a43d28cac5530e8a1d0412685730daa43d42288719068e35248ac5193849a43d28c8c56f0d15463e3a382dd05a61d0c2cb8eaf03da194a7a1cf431fee06f2791c575162e46345378f23019e2d7a8c6c0c9162d41de3389076a3171d143a1870d0e1e11d41308e1aa3131ddc7a351878dc22e2a70dce1b109d42c63a3874521611de61dc8131806606ac38a412f825e04c43bc51858cfa41da8c1c74709ca0b7c26d84d3168a438459b4af38aa62d1a4e1c7410e321c6c5988469220527064e1862b1381005600a854f15e546061e48344a2ff2be45788af507122bf28bec11f15ad45ee0208860a0ef1d1c3a09076a2f31d1c3a086550cae291c83bc1ad20ed45de02087470e8a1d0c439854b0a9a15cc8bb917922ea2b745c38721007d45e608f8ad4a2ef1d143a1917722ea2dd28bbc7450e860e0c5a29175891e1c5a8b9c37d07062cda8b8c54f0cae16c28b7cb5b22db2d1c1bb8a52a2d711b4366516988a212c28b3cb330e3e2e2a8b2c4911e9936863a387430b2e194a577c5950ca521ce3a387450aea152a2e5c7470e8621cc5778b290afe39ec73a8b2f0caa172a439c74709ca1d1416f84db09a621cc870854b0aee165c8b28b41168a1c7c6d051658aa639ec2da871f170539365bc8e7b167921ce2b7857310e615fc57e8b010cc23932439c8731d622dea8b1cb4f16760ddc52251618aa615445a141c580963772022c045038a37728afc05100dd45761528f88884310842f79040a2b7154c1ba8dfc8487090c7a451598afe16d28abc24b0dad37762bf8ddca15b0b5485651558c5a218a8a9c6130d0d454617985f120813e7618185011f39453e18e876aa29b006c2ac8346a2970e9c72c4eff849a3bfa8a4c2610ab5451e1b88070a1270e8c0384f9583562baa4f9c1ab1d3d213e2c5884e90f721ec7ca44298852108c4f94fdf801a424a3aac2fd0ea938b627585111c5a34a26d7c50302911f1e10f87c688af216c7ef42b78d4213e439e843f0a2236bc40b88190ffe344c22b874d0e960adc1de87fa9a1710643158d0b228b199c423881ca2870a6c391514185fa3f0289fc3230ed144f62c883669e27180c78950ed8a2214aa7cdc8090d4e3e6a823c317150d3f360998fcd09a6411a80bc2a1202d171615085c49edb0c1c8764d4d832635326b8c3171ae12afe1808abe84c7008c13142ed85da3db224bc05d092d44ee16d80170bc60b240de4e2780aa389a3fec5190ff90afe17582bea08313bc820429986220a6209fc2e7027d29ae2b28a6a9f0f14547c3852aa25b1244896513985e61d3289bc00f020144d628a88be9a57229c81188ba827f34ac09f511f8ace447a82fc46b20bd44ce2348258a263016c6f84b93971e030c05f80c7172544be06780cd171944b602e836ca257002c00280a0a253167c2a54e49806a0d521f3c3e71c91449e27684eb1319411e17f824b208d3e1e7c38816a24b0b341618256a247003c00480a4a243143c3ad4df987560d342a54de5a13637e2224c3011bc903de22480f6a23f00d41ab511d9f4a23a288dd10511590cb6174832ca23315bc31251179b020d446d5857104b5383e2b58e0f0c4944562b2856904ad444e2b3835685cb0ba417288d293d71b8c37689eaa223353c3a64f5b97222ef40668bc685eb0bd47ad4a878a2a2a1a801c5432005443e1808ef71de609627f9c50d07d1089e046887e81ef089c07b4f618a7e3fca233c4671ec13ef67de8cc89ed30bfc7b4510d8ada0d42724c56d1c91442e015825ca19f0c8438190ce9c23014c0374885811e022c4424247848e3842763c743044a3b1a7f0c5790b6537a62b485651bd206ec0dc80311fc137363508dcca213015402b9034a20b080c45250fda1fa4412883cd1f065d44164a581fb127d440e2a3853f0d99440645690ff83fe229a696ca6505d234b287ec20303fe23024ffc4ef09da13ac4ff46bf902214ba357c6af0d7d209618888251f0139065728e411ef543ee2838db90ead)))) (q (q (ReplayFast.packedGroup 6 0x1cbc0378ea7049614fc155827723162c1223ec98912fe1a9c4ac41c5805a092c84e8104802b2b1c34f81c50caa161c2d4806f21ea0e9c5a38015148a29342a9871b0b5e20c441787dd0fca46741228a2914563a9c79584510d5100560e2869f158e2d1c2c385a900de11f4753824b0a9a15bc50a8775106220bc3ee87e51c7e09142288f2b00e62b5c00a814314b52856753856f0a9a092c00d806f16de285456a82450fce1f7471f834508a20f24039814314dd285687a8b731d4e14fc1258f2b1b3a30b42568afb0fb60aac327914888fb071434f8ac7168e10d42d48b77003643d41478587081e01bc39d85530eea20c441787dd0fca38fc1a282451ffe13cc1d7847d08ee2b2c8ce8a150ff61e2c0924acb8e76286c3fd88170a5222da563c69f038a2d1c87a86550b0e16a40378acb0cba2b142a98ac708a23cac77d8a4d0eea20bc3f28e768eeb195403787750b5d39de2c38e769df711442a986550b0e1c6c22a85af105e1f945148e779ffe11d478f4ac7958a16a432a8acb0cba43d42c3806f09a613843548ea708e625fa354c55300de14fc2b78d9d0d5229345bd8b011c7e352459a46a98aa61a3438d85af10621f74426919906821aa45638a46985b1574037880b1c7e2b0c2288f2a95972ddc26d806f0db213841ad849b0b0e154c3ba85af106220bc3ee87e5048a2b2c29b916923312b2e0388a2a8d3f2b145a381c50d3e2cca430c98b086a26b234fc06f0b0e195473a882f0fca09142a9869f10c22b2c2028ae11556294c7ff84752311218632e886095972e145708b050cee19746db8c2c90c301b4565469f8096218232ec02d074e371a0e2c65d0b5201bc3a3874316ee2e145a385530d3e2dfc3ba8e77164a198405c864b038616640e28b049cef1a7c5bf87431a7e154c0378efb1a3a29ec1e48e7720893bee009802102ce27de0d58a7a8eeb1b6475090f522cd1a7e2a9806f0e8e1d043a190370ade461430e8a7b164a0ee401083450fb6193c05f8aab1b6e02e458281c315ed1976562869f0cba195c4fa8b248d3f2b1434f877521ea27dc4d747758b523a844d7469f8b521a7c29f8ac50b0e1b6403787190eea458439c85af10621f747538ead97122d1c8ce8ac89d4f00dc78c47758e320d6c2d4869f0a7e2b1436c86290b42161c03787470e821a6c12990f5168e2b245998553004a16bc418882f0fba1f941a2824507722b8430e805b16fe0f2453d914b0eea294a036c02d074e01b2562c5a916ed1a7e3a387450d3e152a4fbc6d922cd27d68c28b7e8d3f16a42b7869f16fe195c5bb469f8b5215cc750856f0a9a161c037869f16de2cf45bd85af106220bc3ee87e5233a09142028ac515ae2a7406f80551e8e38e423a8fff148d1a7e2e985a90ae63a842a6858700de27d434f84a713091a7e3a089f7141e127c5018b7717121a7c7564ea196ee394638d8b8893eb15cc2a685a900de2ddc2e985870e8616bc41787e50ee61a344fa86e7136527d64fa8fff074e29322d4c3a51ca23a8433f85a908713a862b48feb00de1d1c16e874505a6152c592859303de37645824e518ad23fac5c249f98c5e18e44fc4dd9838e25324f9c5bf0a9501be1b8914700de36046ec45a98cf21394269918513e60fc2037d14700de0dc42d48f2922dd382e39b84b88cf3139426983eb206e0fa22d4d14700de45bc33c8e290b5119e62d4856906e2382c2e785cd0b1a19e481b8e9f035639441ce86869ca3451c6ecc06f22dd19e627284d31bb22bac1f5867907e1382e2d484d309c2382c7788ea69c170b2c16c86c30e6e09626ecc2dd09ca0b2c269861307de19fc0de45a99bb2451c037837105960b648b18a45169e2bac7788d811e520dec5be8b5f0b5211a42358f2704b1376603791471ca20dc46c08dd90a6e382a728d17314760dd451b4e0b80de451c6ec837105960b647288a3b06ea382c51b4e5180de451c6ec837105960b641c1837d166e382e5758ef11e5216a45be846908d6055419b82589bb33764520837d1695270e3188d808b533d0c575406f86e201bc70885a882c70b74165816302d215bc0de49bda1623c8a318c4e509a640ec7ca83ee80df46b40378371070a18c44ddc01d0e3f1c64406887313761c7c38d89c323262e224ddc4db09a61d1c27282df0aea43845c5480d8e321d143a185f923362d122fcc7190e3e1c6c5949193168500761ad874709ca0b7c26d84d3168e2bac2ba8ef110e63604794819716a2438411885770b2e0ee4228880d003a2d945c1846917021a34355884b0c9e0e267028d7b15b1007643985770aea0e242d891710caa197400e903b16fd0e260208d8107722bac0cb8831105e20ec32783890b0b174c32b85f887130d6c1c48b61207616121c4c4db09a61d1c27282df0aea43841c48d091c0a35ec56b480da2fe2bfc2e98657217e45c2318c06f06b60dc45a38f2908d2465a2d5c26512dd16a603790b106e2291451b8aeb1de2360479486310a9e15442d485ab148e293430986c3135d18c60378a370aea21cc2cb8a4b09b6134c3a384e505be4384527857706e23ca48588a45137629041c48631148e20f42e9880d0d1a11a452649bb86e23ca422888730aee3bc4118865b08d2293438d868d0d56213441885b08c6321cc2cb8a4b1b020ee457581970aea42c452282dd05960e2475081bd148e) (q (ReplayFast.packedGroup 6 0xb741698b3d16822c2c2b78b5123062bc40f785f9038e219c4a68041072628da010c06f0e8e139416f84db09a60e245928e4d1cf640dc2b78a7316a243840108aff0b962e0c8ca82d117010e26592882f0c9e1d1c27282df09b6134c1fb8b790ade2d448708aff07122e0a1fbc82f0c9e0fdc265c38f1ad90fde16e82d303de01bc58281c7147225341c98a5287eb1d1c3a0911886871d1c16e82d30e86192c05c859903d90cfe3a387410f6507163a387410ade06b43124175805a20aa021c7e50c9e156c42786eb0dda1dcc4db85e91331005600a8b46807f00fc4f989ae807f16f42a54015802a19e403787470e8a1d043a1803f004a010c2ac81750ad20fd41e0897d132e26641a2854b0fb615dc2df858d0b1e16f44ca89930cb217945c186db0ee505d6021803f004a03a400a867900de134c3a084e102ea15cc23981c50afa0cfc5b38455133e26342f78d72867f3b346a483f6838b2d7c5b983c108aa26320bac0430ab200fc01280150cf201bc3a387450e821d0c0ba81c516be0f044cb8999068a264c2f2854b0fb619642bb864f16e21dcc429859515f62dd4374855a838b05d402180150cf20fd41e0865f132505d602185e3007e009400a806f0caa2ddc0ba8d1d0d1505d62ac857d0b6620c43ee8ecd015629b2021c01516da00fc00a867900de010c0ba833f0686132c22a897f08fa07145b7447d8e8e1d143a090370ade29bc2a585bd0c390d0e07482cb09a602141e18149131a03b444a433f802a19e40218175007e15f419f83c316362634332865b08aa2c7c5c0907716f50cfe01f80150cf2010c0ba857d00de132c22a898d084a35ca0bac7450e8215cc36687190e622ddc593833f16fd010e01f80e9002a19e403784d309c211cc2b98043068605d423e897d095a265223ec06f068605d420884018802261c2558982880312b425489aa8687127c24e897d0822260a0bac71900de1d0c0ba8343080226042548411134510063a186e1131612a420889ac86872664370898e82eb15cc3a3874102ea40dc31281ad068629dc0668b2086871d143a185390e1a16541fc8b7082eb1d0c5b785391a11010e22887470e8215f46b986550c3a2dfa01fc0150cf201bc3a1804308a20fd401f8021078625f44cc8343095a127c25487db0fba26544c789910c9e20c4370840108fa05d42be8419163511f63a387450e8215a42a5858f0b7a1874684440180de0fdc20081758e862dd48d2871122922bea01fc3f51592094c0218451002a19e4037817508fa00fc1e083410fba20c45bb83f78afa197c73a403f84a605d423e845100de00fc753824b0ade3d3c5388b6f03562c6459188310fba10541a0403f84a6132c0ba847d08a200dc03783f700e212b4254855d206e349401f455d965a2dbc3908995082226aa1fbc3f7165a291c5b7872123550fde037903714420fdc53744cb96f640dc53a447d8aa615745b94175806e0d6c20081751e3615a403784db05a61d0c16c84e107523c044c58a1909360a1c4c0896511f61bb456e44018ad201bc3a387450e860f044be8999095a127c2a58995131e163c8c343f7a352468a021c04307eb00545b640ab80424602021cac900860f041e180ab038a0cfe81b8a7a838b15a43a387450a9616341fc8b7882eb15a40ba90371a3a291c0678b1882eb2884538902d019e2982055c3c30782094c0378175038a25fc19f80710156298c53a8a6f0e423b948ad40aba06e2cb4523811f01562b5a01fca6314ea29bc01f8a5a838b00dc00a835b07560fd484e8100807f1c84024803f07f2071452e8db714e50fd61e1803700d201340a181c587f6295a0bac253002a0d6c03787411d4e092c2b78b7b02ea11f2021cac9002a19e41ad806f12fa26340218f1b02eb07141d54043802a19e43a0899700de25f402186a1132a12bc20d899080872b2400a86790e82265c27a806f04a61d1c39d8a1b00862dcc2be817516f640dc2b7861d14ea195458d41758aa615f432f85b3106220bc3ee87e51d9a00041fb83f506be01b621f84cb1a51010e59887470e8a0b4c16c85690a96164c2c7828516022e1c1328966802b2b140368175002a01bc2c383a714a62ccc2a8857d1d6220c441788350fba1f94021412f88021fea021cb4700861cec319801b025d161e03788ae80db2b145798175002a01bc39d806d106220bc3ee864f0fca16a45988a1b168618cc526865d15b6207c2c346338afa006c71f811f1ffe0d1421f8517075e13cc40345a982ea0054037857304a616a45a28b29157218cc1d38121146d18ce32787470e8a1d0c4c5854b0b3a16545788b410c722bda2d4c2530ae601bc3a287410b521b3422883472332009450a45a98e522e2a036c57d02ea01bc3a28741171215cc12985b50e321b342288b4716662b2401283470fb6193c0908a530cba2b8440f806d1609161e0368b0082eb43d45c48015171643d42d4806f0e5e1aa40ba8587158505d659d855d0eea2bec025858b09a61d043a184e101d2115440584730fb6193c3f2869f109e165423a8b710e2209840ba86390c66281c8388a088d531cbc3ba86a916091dd63a287430b3a09dc38746a9a1ea1cbc03787430b0e1aa442784750e2209843ba855a942b3bbc51446a98d521f9a3bac7a50d531f74756469f8e8a1d0c386870f08ea09dc4278afa8b0f) (ReplayFast.packedGroup 6 0x178c2078d8115d6134c1f78097138621cc03ac58d0d1634bc1a140158002005457584e509a6178c20783ef00ea3ca424e802080eb000400a84a315d6139426985e3081e0fbc010c09f029d00566c0849f1e650006037802100020fdc8588015038a288c2cf8d5300be2d44130857300ea37040ed836f08ea123c0b18341018a2a3a1a0d1290fb61f74428883106822e041ff8aa286830d041ff8b830af638921a0caa1154a1c6c2af416396e20ffc54d407587ee07146a9805f0b3e42c400082d305b201d46b6836f0922123c24f8ad5050e046c561803704963ad40b1407587ee07145a88573002a0004010806f0cbe0d0489487dd1062033c58f807505a21c8459091a1160d0d060108001019e2c2a0e2c01507ee42c4000802100de071419f865f0a9e0d045858af10082110443b81c31b422d021a0c021002a01bc00083f72162071419f865f22521f744188b3515da2c0c2e5433f819e2c5a0e2c3f721622ddc00a80010042103c33c806f0e8e1d0c32f854f038a2bc42bf8041166a110441781c30c9e05cc19f83c514ce3474098853f151e2c443298b40867f09841fb8021081e19e4037874312fa26648ba880d168a265437684a7131d07160378001002a008432f91290fba20c459a8b04802b0004010840f0cf20d0400a8b3d078629c40678b190262031454e401586820fdc85880010042103c33c806f0e8a40dc2b781c5067e0fd43008b510b2e00541e18a6f14e6298452e855314f900561fb856f16a200842078679038a42c4000801500de2cec265918316162bc42fc804110cd0d061fb8021081e19e416e82d306822cf4265856f038a18a45a88b0b03de2bc40e3894e86830d041fb90b10002008420786790a762dbc0e2918d08f914ee000801b07ee0084207867900de1d0c2a98dc50fb61f7432788311332157419f853b0caa3f822aec55307ee0004037855d15fa15fc020915902e6098437191751a1115761fb800100de2d442b98b7b05a234248d0913322fa2cb21a0c021081e19e4037897c8003005400090b116b500061fb8021081e19e400083410712291c51b9037067e14ec51086550af22c6a29dc021081e19e43a38745206e15bc19f854b0caa15dc2cb8b1b14e5132e3a38745167a2d042b783bd8b2e152a1a0c0010042103c33c806f0e8e0b743a282d316de2cec52290370ade07145378b510a962c5c1e18afb0b2e2dc40f781c7072e26fa000c389077a178c010840f0cf201bc3a38745148a292c51b854f0cbe165c1e0854b0ae62934265855d1d7a20c441787dd10a23b341a080010bee14ec2d48a2d1bba070c6d045a98b2e354c02f826106de11d424786ef149d1576522857f145a017c6e0868b1325132e38d8721149e468451943bd804219641c48a45146e15e41de8a3109962c6c51044cb8042103c33c813107fe28921dec021071228dc1e086590c52178c207867903f21a144c9438980a638e2055c55f209e1612010c3f7235a2d1c5b68021002a2d6c1c48a5280430fdc0558b6d0042153c1de8b850e8e1d0c2cb86530c9602c40e18655099601bc2208b0315d911060208ddc877b02ac5b680210a9e0e3c1c9838f0b4601bc16982d9165e0ef46bb8fe505062b6457f896504ce45da1dec59f0b362bfc8bd8b8281631d1c3a18597234d02ae5b680210a9e01bc2e98579077a11042ae80b1015628c458385a9023e2b343a1838f0922262c24c8981104e1b9c59040ab96da0ef42ae84410042153c037874114a616a43ee838f131226ec00d80ab208a17d44fb89408b5315e432b854f00de3bd2058c55d088215e401086570a9e01bc2d48831105e1f743278b2521ea132c0588a37149a02ac4058a210b5e28a2058d0f50fba00842a7806f01622c445788b010156202c52e8ab10b5f06ac8ab40b1804218a43ee85e521ea153c03785bf016216bc51c40b195e22a240558059016229722f2c54f00de0b7416981c303ee28e457880ab003629743bc90448b7f153c58085bf038628e22dfcb43154602ac02c80b114e916be0e185790ba646843ee854f0b5e1a3441345af968a2a940558059016229da2d4c0210a9e01bc2d7858723422e2a2c3c719232639422aec4410af2008432b854f002a01bc59b8b0f147615742c387dd10622cd42d78af50e321dd48c98b568b0f01bc0558a6903563bfc36b8b550496202c55e455d803615e432b854f00de0b2c16c8e7510621f74055904514d20ee40d580a720d61b5a220c01507122d6a1e3c02d0c5201bc16e82d322be3a4c57a8a9303ee072c46e43bd96da0fdc1c48b6d07ee15e401086570a9e01bc1de8a370b6620bc32783c709962bc21e3c1c714710ef61de806f03f239ec417883f10621f745b683f70af2008432b82dd05a645341e343bd80de07e473d882f107e2db41fb85790042195c16e82d3077a0f1e1e3863b071e15721e3c1c3038e288c51643bd80de39ec417883f10621f745b683f70af2008432b85d30a9e005439d8743003641141de83c70186161c4d9863b0ee621840e181c70a2610242208a23142e1e022c3c06f16da0fdc1c781f905ba0b4c2aec6290c7235b40f7894c87ef00545ad4021802a2d6c858802116de40dc8c28a6f162e03241c48a4480431d1c3a280210b2e152c2b78b7e872735b48c7402193ea00821c4c3931c210086010801500de))) (q (q (ReplayFast.packedGroup 6 0x2e2c0e5917516b5072e43c8b8b160a2ccc3a387430b1623743d48af71cae070c57080551556072c5778b8491bb2c142c5887917162ccc0008ae900e2294c00c87450e861f8446e8b891e2a1e643278af71cae2b8402a849315561c5c0e58595170923763a087430e521744711887308a22d1c8cc8b7690f32c1401e8b3300022ba40388a53003237843d2879b1e2a2e2446e805d16b621e442948dd966601c45298893823e2b8243cce2322d91bae000874505961d0416c86ea90ef000457487450e8208c411a8b890e62427a375c5650dd6427a439c7450e863432433cdf708da0952119c00115d21d04118823504662e2456487291ea1218629f870c90a70b4c16c86d9050a3722198c41b066104ee076813a90a30c7c0c582250f9e348c09b913b2136004488490ae900b0c7483f415182a20a6c14b897a82a3255c14e895e8157054405547618ade3ff2293c7b52029120e0048e0685331b8414c412f8a321cfc21f84eb0a4e205c68888050ec61d8424182bd025d1ff635084f50ff9172e17185ca909b147c3b3484b86421db23fdc3190ff520fe14f8d8c90731454517481f885a203618b915490170c7432e423b985e08ec6564807863608346a144cb8a2a132a3fdc29f1e1d1da618e87688f67357c037478d862e18e40578f6a8f031df43a7469f85ba1a7a3bcc379070a2f3a38fc4f5087e03bc7cd46bf8d7e21e2377cbf90786313a375d16b04a90d0e676834319ed16a617b85a88dcf0c5443146db9c2e0ce236bd1450a5d1aa610386668d3f00040dc469d85622d8a33cc00105ba0b2c10681b88cbb0bf419c43f7841a0fda325c2e916c517a617b85e88c77089483d4429885a10a2319c37d17a118c682680ed0f1918761e387d88bf3141423945e9854a0ce22f2c29f06b5174e3078f7a825b04b47c2845a865704a43c787d50655172e14b832a8b7f18447db45af861205222d4c29f1dc1096617b82588b0f142c6c34575844a0c848304259844a0a7c12c455f85d23f9a2aec225053e0c64141454f9aa214ba29dc321202d132e211852c88fb2b9c0a64401841a352a1fbc31b1bad0fd60cd81e8878f1afc43643898a4213a21adc2f720b50d0e1bb8be486830e0c81f433f86e62f7217ac38106f6339a16fc209065d09c617b915c834716543388e3c82eb09c474a41558a7e1514310415181de03ac44b40ab92ba03b444740778aaa16ca03ac3e708e20522037c2f30be213bc3a740438aaa2c8a01dcd551ef614040a8401d804e0d1a00ac501216d00060008ef105960b6400a807707362ab200ac01516da000400e87470e8a15d44298b85000221cc00e859d171601bc0008ef1049a00ec7fb839b1b020ee40218aeb032e161c5c48b7f0aa202aa021c00110e600742c9801515d605547a18b5e803b0054000887315d600747a1804316be16341cf87371b02454c2e7404380ea00540008aeb003a3d0c5b48ef1049a2d9c3468af90aea2c4c4398577046201bc2a8871b22b220c4417884d0c9e1f943558e8d1c0a114454b8ad31e52374c1c58a4116963ffc23a8e26803b01d40008ef1049a05d40aa80430736058c0008ef1049a01d40ba815500860e6c00a88730676068c2d0835b0e3e465c00e41a3800240ec5bf80011de2093403a817502aa010c582804102ea05542a7862900020e6c7948ef105be0b4c57581a300de1d043a189891316224c5c584fd0b0e10040e083151f0d010e000903b002a21cc2bb8ef1046201bc3a0874316ce2be44e1863116c22da42a8868d07163ccc38d8b4b08a21aac021884a82eb00041cf9025138505560008ef105be0b4c57581a3002a3c9c5af4075800221cc2c78b7700023bc41268075207621cc2ca8077170a00041cd8d811de20934439857715d6065c037815500020e6c03787411311058e0388a5282ab0ee45c48b7f0aa2174c2c2883910761dcc418869d0abd01de00a8b6c80eb000443985950b1e166c00a8aeb00de3d0c5898b4b16ce2be45af8b650aa2400200ac001002a0e84038404592e60a4c4b34015802a00040228f952076291c0658a70808b294c00a80cf01962c6481b8a60802b00545298077000201d4439806f071205542cc8175068619540b18a93169e2c3c57a854f0089058e0aa800102ea21cc2ca859900de0fec5448aa510423a2c541415582c605d40aa416387122d4c00083a11c220f1a03bc001002a21cc858858d212601da0aac3fb07f22a8203bca3b07f2292a03ac001081e270c00a83a114a50056207800102c60e7c00a80751f2a18c403b865f16ed01de4c983c514f501d600a807500ee197c20d89a880ef00040b1839f067d01d60008aeb0bc60b7416581bd002a103c1a08163068601dc43985950b320e7c2ba874505a61d0416c84af09521b347998d6f00ea0a3419f87410cbe26c44d7889912da2674750829505e900560008163073e178c207801509523ccc318868a802b00040b185e3081e00542568f330c6236ea00ac00102c6005473c800102c60e7c2f1840f15d63bc479981551f2a1a2a0aac2dd059606f4224821302a90d060008163071607165c283f916b5058e2f1840f000221cc03789c302c642c44de85970d0a197c4c2416380023ca427285e3081e360482f89c302c6033c55a811b1599058e000840f1386058c0678b0f07f22c720b1c00109ca) (ReplayFast.packedGroup 6 0x7458291a51316461c4c3401d80462ddc0588b850b1a012423a801f16b6045c0008ae90e8e1d143a087431312262c399854b171215342b38b47003a1e942ad82610dda1c5c5c540b180462ddc00f87430c52262c05881c50c562db433f8984816318a40b682dd05a62c940f78dd88093008c5bb801f16b6045c4c080bb170a160c02487eb0f5602c4582804b02e21d0c31c898a8163136c27080b08093213c1af8b05009238bc57040bb9302008c5bb801f16b6045c0008ae90e8e1d1426d874109c216344c487330a962e242a68567168e00743f3884f160a02c6717849b0e561dd200ec0270fba1e6c00e86a702b5008e0b1811700461cbc3ba8b05003e2d6c2be800115d200641be918b0a7e16545c283f916da02c47828ffe8163000457487470e821f9c3f4879b106a367c03b81970caa195c30f8b7e8047007c5ad84db09c22e2c0388a5306fa008c570849b09022602011c01f16b601c4529837d00022ba400c8b8b0afa15542d187410e86008c58280dd1bfa01dc38c8ea10176195413080b10ab6386c5bf87a50f561b8436e879b0a7a27ec2f58d9e81bb0df42be882f0c9e1f9451c8fff08ea02bc7138aaa8177007c5ad837d00022ba400c857d0aaa1d0c05d817b0dca03747ff8dcb02b105ee70d86e113b903760cb85a31d421c641be800115d200642be85550e821b9436f8fff0fce1fa43cd8827106a056c2f5807704622dfc32a8d6481771d043a189fb0dc6276a058c00115d21d1c3a287410ad6420c366819708a211a45868b46804700045748555003e2d6c08b874304ea0df42be898b12ca1bb43718e131ffd007e08b80bb003e2ddc2c889b8803f02ec06e801f16da0e140178a52803f045c05d800115d2155400f8ac900461e6c418879d107a05ec5c58393170a067c1f080b114f5067e2bd800115d215542d187470e82401475085b122e2195475f8b7e81630004574855507720f7c5bf819f0b09007e0008ae90aaa02ec27284d3051611ac29f856d1b562dfc1dc81cb14f60fbc0cf801f04be1e74555883d0b0a02fc5c280b11649072e05d846b1b5603741f08b6d070a294c0298e5881bb00045748555017605ec5c5811709ca134c06e81cb15c208cc0118ac9051611ac2b68dab07de388472c814314a601cc00c8f4084671e643cd864f106238141688b05171215c45a8402380022ba401187450e82056c131823117121cd46fa41cb817605ec5c5811700022ba489684910a7e39cc1458b8915920b446c1826281bb01c45298d7b15c240a405d828b08d614fc6d5825f07c22aac05e8a7a817705ec5c58117168e02ec0388a5301ba072c5bb82331af62b82119c57b00022ba42b080270a6e046c56482330e3216d441887dd0f360d140f4815b011e065c1188d4514f508ce0008ae90ac212e47328451171200746a482d083970e448128aab01862c9206ec07114a62db406e80cf164903765b6807114a602ec5a3817b171628743a3873b0e821d0c0e58a7b1312262c119897d077e0f041dd8b7f03623d8431286231e222504896856b0ce22ddc7d28ae117122e14436868d05a21d7c3e6882f01ba114c23d8442846702ec0388a53039629ec0008ae9168e1584013817b17161d1c27284d30e820ee41f48b0903623c443ee8b77106215ec78182d10caa420c5c441cb81962db205dcb4701762ddc1c18162817700045748b470ac2009c08b82dd059616446d3873715c202ec529838116da3fc48128b7f03722c941fa879f0fc2046c56485371c1611441a483b9079229ec0a180a6817716445a3800115d20b2c26982d909c2014c7348e0d159209745c48473017505ee8d08117966601c452981cb046a09945bb811702f62d6c24c889282f70004574855500320df46fe88310f3608ca08bc00115d209945bb8555039608d40bd8b3300e2294c5c5857b04ce35b45ad837d1bfa047c090882f15c22b243f280df022e3ffa133c2651716099c39c8b7716660004574807114a62c1472188530f4a0e0c3cd8b471b86346c564426784ca2ddc0e5823500e2294c599800115d2099c5ad8d53046a2ccc2d58b0484cf155400c837d1bfa27641488ee884cb072c1328b8b0e5621ca132c1cb02f62ccc0008ae900e2294c00c82650e622e2478a87990c9e390c6cb8b0484cb2ccc43b81cb046a01c400087470e8a0b2c16c86eb04ae27444e3826504ce2c145708593225a152c5ad856722d908d65998719046a21cc5c5871d0dd62e2211ac719166600043a282cb0e821d0c16c8b770e42459c5c4870f0ba214fc43341cb839608d45ad859f00e2294c599811f225a2b8211ac1cb0e8e1d141408b770b2608d42a54281966601c45298281112508ce119815a850315f40008ae90aaa01c4529837d039605ec599828122ce37f4090882f15921f9406f8fff08ea044a0e5c26116660004574807114a60064169874305b22c14142828309322d6c2ad87a50f363c545c482330926056c29c855516ed05ee599800115d201c4529801905a61d0c16c81cb04c21ea40bd8b050506043c02e8b5b0ab61e943cd8f15171214e4119909716ed05ee0e5807114a61d1c3a2805f02f62d6c2a5823516ee21e61be88ae846b2ccc0008ae900e20b2c16c85650ace44545c4916d046a25623d4c2d305b20a1402d828683972ccc0388a530396016c44941cb90f2)) (q (ReplayFast.packedGroup 6 0x26b604f8fca8fef436c3fb8d708f2b0bcc3ca4965841a25924d5c3ad08150d2e1a584b68e3b0a6c38e41cb9d12072a4d4c2ef0841269e20d84c0934b084c2f449a3813e10024cbc6131b75265649586e31201264e846801093231fec89886ea8257180409545bf8a1e16fa4c3c6f71099109e2138a58930b0be4763829f0e0e057c7af4981855e0a223bec77d0fb125a67b28d4f04692596152907492bf062c1918645041e29246a187a30d2e16743008720929f084c85e494785fa43ea47dc5c30d15141e2838db90ea51b0e36182588ba31ce42e085d10a95237635787390b823a1c2a544478a0e1d5c3a982c50c2a180c383846f088e191a450c44b1e9521de31e847a85730a5c15c458f8b1e156c2e446c986121b2454c88770391227604a809b0021156e2b285630ab508162f88204912745040a946c98072346c7c7855a8a131114284849f0d92423c07e84491c9611ca43bc3e70ab51876277861c898f13bc26387d888e31b848a1419f8612143c0cf81c9007211c41ac856d0ab50cae17180ef052e0caa439c7350ead1176077845c90df08342d448678766152a22ec6a508b9217e3568b3890b736ac79a8dae8faf0d9c7b8864110991e0e01a8dae82e70c8c0b9412d8d4a04b2193c7d70f063e841934853861205ca427c5e30ab504e609c814c907f45047e08309029920f614e8d2c906b0c840b9482f85ee377a22ec45d097a117a413c0af11c91fae0a190e50209069e0d382468f1b089479d825c8257062c162822b037204ac39044c18f8e12fc3c640bb901202ec43684c1102208d23f4c2910526272a3f0c0591afd1d6e280875a8f9b00c486281008f8f0c5c20d863910c51f063098400899713b426547ab830e07ec83343bb863a0bf428583ba8f5300dc852479f859a34da075c79f01d603bc450479f913a03b44e74047808e38d228bc3af0a2d1e7618b8d188f330c0c36947958be210642778d148abf0c5c277855e8f1319dc623478189de0cc23bac42d22a11d8617e8ee28ebf1a242ea868a8e773ac46c18f1484ff09fc13c82e08e6708ac7dc46f58dea08b41434721841e34d238ec4ef0d46216c3ec455b8612448213ac5650ac61d4a073c27504da039a102c2f3040a441c3a742ed8ab60bb2312c2a10c49136628284d8835300040d4434186fe0d0238bc2cd21591c3e14887c68e0b00ac69246f985f23fba1c9c00907251bae18c883e8aeb0a842ba407b87ba01ea34fc2cb0d3d1b7e01490508dbb0c7c87c44e78b3a139a0a3c133028d1b0618f8b588cff04d47974657860241aa312c31f0d81187e14a8f5c8a2f145c7cf46058ac629aa123c001048d178629083910ed5175e29082fd063a0eea2e8c22d0d310eee1dd8dac84a70c24699861b013e36941298b4c8b9713bc45e45b7863a1be22dac18b21b916be3a090d08b570c8c170458b83623dea2c2c44f1ea9160e18f828c8abf10b48aa455b8f222064546453d815e30fa27ec51f10e9115e27a86a108ad131e6a790ec8573131c15c87c089f71b9439144f78e46217c19744db88661a2a11dc3011b5d072628785ae838f18a411d81c9038e30a226cc4311c65134e1bf8f0283333234651819918250ca66b88d0f065109ae376826a898f131c40444d195ca00540a644c790de1f5c2e544b985860a0a135c21f04d511ee2fe847b0eda133426c8d55058e178223dc2c3059e355426885e088df1c1c6cd4459863e062c0f98133060a0b84115822d060e114e04980990021104e2098f7688872e3c5c9912f173e03245fa43f587ea2ecc637812118a10fd61fa8ba7023e315a1fac11d02362f1a051c00b000a028a1e5c2251f3104ee27d80ed02760cf43ca87930fe620041e584c708b10fa628b841706ba10321f0c1931e250f7e090811f18a50f26324913e877f15946ac43bd8f12035a1ddc2650ed50e7672982aa8727003c006910e87231c14380854a86fb1454275877d10110d2617086930ead0c1e0c581ed1a6a1d840db42dd8a3e453a0d9c3030ead05ce28f85010ed609943b6412d89ee03c40964041803201048158172835306a40d982e085a3151415082250a8e14fc5ac4281860e403c7b68d5504cf18142a542658b2a36cc6aa426380b20da212fc5d5077908d6275852a84670ba47b28d1f0abd072e3898ec70e19067e01a83e706b215c43ad407b8bae01ec1db417d8cf611ba0bdc57b0aa239aa03bc58b083a3b9403b416d88d63b720b1c46b1b1504fe2778515150e14ac1589110822f13bc28a878081bb00c478e40bb89ea3e6a024ced9050e05f2011c4fd027d007e4fc89c0803b008c5bb81170e6e01240118b77022e007c5ad801d01ba159c26d874309c216dc5c580bb15c2126c24089a681bb000457482dd05961d0c5a3837316da40947848b2503722dfc0cd8946809300740118b77003e2d6c08b80490b1e058a024c01d00462ddc00f8b5b022e136c27080490936037405dce8b14a60dec5b69025073a2c940648a7a8093045c00f8b5b00462ddc00e8049171602ec16982d9134a1b8c4b4828d0b26058e4dc80dc817701240118b77003e2d6c08b8e2f160a2694371855b0f4a1e6c00e802316ee007c5ad80bb01bb380c8b640bb822e00045748e731cfe2e241318ac881631d143a1858f0e19012600f8b5b06ba00760118b77022e1d0c02484750e6e) (ReplayFast.packedGroup 6 0x7c76083c714ea07d42df8a25081e06a2244cec1003e0f1c53a81f505f214943a18521063a416c3b586410c7a178415587010c02057c0dd814f0912051a0fac2f901721d0c18e833903ea0aac0c7904294db0c742f04a439a7a165470a4a41863226fa512d0cd1482033c0638ba09373289452189b9185d0f1e7608213003e149405c843b0a420c743b581f503461504765814f08363dec6238cfd104e0f1c24f8a6c83eb02e481781f4825705dc095852705c10c1e18d820d05f20f441fb830702ee296a22cc20d07ee05dc22c4a75802e297c539c5e3204d04ae116817902550f1e1e388ba87131d0c1c443c7878e22e445988b1117a17bc6e64a718ac6428a266c4cd1c3106a62e581a9114d112e22583e48187030c61a4a6f852a0a6c4aa40c3993e030c5e34a6d917629ae2d688ae94d328ac0a74a67934e24e2531c10f14b5297647488d71f76239a52dc14f14a7114c0a18733821a1cca088ce0901460442527c0af11d506f685481bc822343140884a43944a311a514c7450c0e1a7a00fc01f1d8927fe106818b05f23dfc20049899c7206da4bfca4311c91e8620d87a0906714fc76a47a18b961a72214c1350f41007e2538ec1003e2b9452a8c9520aa16dc21487350df2449c34e401f894e007a2dac6890ebe194a0d4d1350a52205c3fa88b121b622fa00fcec1003e084c29281a904e2269405b82cf21ba10dc20d8071219906a60388ec1003e084c17c81a906720b3c86e841b0a4a10dc7c480b7219906a62508ec1003e084c03886550b6e0c940cb852512fe070c2da8437083606a40338bbf04161cd439787370f7a2f845f18bdf106605ea4bfc28f1d82084c4bf86131b4a43744d68ea7031e3c6c29f8a2892ff106c4ff9135035214a4033881b0f1e04a427cc8b306fb03bc45441a992b2262c4c4837d12fd01ae5f8806b174203245fb406b97e2030c05f8b96803f3b0429281a912ca007c27c809f094e10f420d806a89f33b040d489650b6e02e400f84a10a4a27fc20d843b016e32ac6238a4f104e02fc27c469d917e229c40688b8803f3b040d4896514b63b040fc81a912ca16dc292841b087602dc62388270a5e20742538a530f0e1a7400f41a99d820be40d4809f1b4a29740c5820d0df229860db856f1d4d29760d48a5b816e027c529c525094e01c421e841b099d06a60998ec10b6e0be42928a530316083418d90bd083610ec0d48b6d159e0b848748cab17ca432c06187a3188e35048774a59a096397a2b7c1bd0ade06da529cec10b6e149420d843b016e294c623406b9956432c512806b188d295e4068a42947705dc0878e668353106c76085b7035218a44ff8a57147506a618d820d03160be41e887a3105a1ddc0d487eb1ef1295e28a88630dce0ac448188fd0842241a529c0af146323ac47488d711ca28c446f4a4f988a290e4d3893289f323ac47484f914852936493880d1241292e05788da948f148443a4a458d121a1c2dd8600861b0c4418689089487246c46f881f123d102628983af08221022384c7090511130649b84c111cd29066558c2f018a2f0251dc92711ee02ec49c49ef99a231740908be493d343ac2d549c79e523e3c0df45ab8e86062c2d549c584ce34d23f4c9c70fd227144ea48399072248a4f3c20903fe23924e3c7e9138d2736087810d0021271e14e8297138d272e2898968938b0a6c4e249c99392272c4f786a713cd27264f489cd0d4227224bdc97b052a258a117c22f0a8e060a51bc30502660b847d8818b0ca528c628a89a88fd30a543f44a2f844a0a32303c6190c0e152a516c07100c128ae4d780b69453194c3414a25944a031c05f8c18944b391c655446587d611941f7445b8d42116a510cc471a02101467b401f8172007c6804a1d823a334250dc001203d28660578c468c6733a41a0863319c502ee07780ba899f2f9462380bd183106a60c5830502661fac69a81b7029206a42678a190dfe43aa50cc49b094e285e6b68eaf1a8501062b08040942b00ac0e446d3820a004404981c884a726bc12946178c2e1b4a506c22b0b5d28260c5820f036d281e0ba817913f7180433c48398d4e1a8447946bf907210b435f49f982ea26fc59c81ee93ef01ec86b49f5801a001408249f3948619043b449df823631624e9c50f13a5277610b90e693b72ce43434141883e05022c1c1790b0501de01380768d3b021434e447b8c8a11ec43a84cd14921bdc37889d91fae42ca4ecca43227d274e4ec8323061204cc3a08fd913a62b947bd86ad0d7205543238ea51c02038411791230391274e1848ae5216a3b8c35689d293b33db4140900f13a7191c37b913e93a303bc09241a1811e17cc0d049cf8c5e37ea133c61704cd062635280ef0311270e28980af082718bc20949c193da27ac4e94995941a282c4ef44c98146378a160c4c9058124b64ca892c908301c45f2480f8a361d92355c6ab1082203a4dfc7451b21090e6d2809f060a04cc12181bf0a863a244dec03702d1090e0998305013e36941708243037d26ee0338fec932f084417c861303161fcc343868b0372190c2b485cc929f084c4cb486b85f2253a3f9c27104220be4309818b0f8242a434547ef8426416a09dc08d083e04ea34ec06720b913e62f784f91afa1fbc3f98d1110d61a747c149b9819a2fda4dbc613013e3d9a4d7c20f0b69))))) (q (q (q (ReplayFast.packedGroup 6 0x18c23b412f81ee108c04888b509da145429588171a222aa40978903101a2362097c091116a03dc095842309da145429588191a260bec09983190546295c47288e9146217bc112874b1f623e9c34d8b4907261fec81e86ea825713b428a852b102e344455488191a2604ac097813f1206241c2038904827f1be40c582fb026622ec370813d0c52201c0ba8277171504be40c8d13102e344447288e9080e239a095c81f204624ba07bc091116a13b428a852b102e344455480f710d622aa07bc213084622d427685150a56205c6888aa9025e0c6c0c5812b120e045448282b7098e04f447f88ed0c52112456780f7150104ae0c5831b0426205c68882fb0266290409f813d0c52201c0bc8601080219e40dc8093025504fe437818b0636084c40c8d13102e1fd417d84ed126a23cc177874f0bc6100433c81b90126116409580ad100e18a41e3412f884613b445a85150a56205c68886251032344c0b084c1062e1b844748a5d027e04bc14f82250d3637ac4704407880e2d8a23bc43b07e9101e1588f80857b1cfc1d7862b1a763e0c2038477057a1f2a379c9eb0dc22752312caa911b2408c48242d18dca2422128c10b14261b84484416190c605847c0863911c5058631c88e6821b1bfc18f813306020a8416882250de620bc51d8e370a960434312906902c2004412b819104a1024604888b08eab0a444e845f58ada15c43aa44119b2a42f2048c5250122054a139c8cf0bea24c2048c42308221eec1918521003e149443a809113a61c9c4c4820720261b5a048c423119e14bc047881904e61e4449885d70121274e2eb814e91d716dc0a947bb91d614940a9842309da3b1440c8d130f76143c7db85e30fe236144c4c01f11491eee00f87bb0a2a205645e88151149254e18f8dde91d7108c297452d8c8614b2451c29312092146000812a905f0a8477e4821a14222aa3f2c18b141244ec2b7800113f11e5631781fd0f291f667ab87d88f13124473345d78a1e175a208c41111be1e2420d8525087602dc50c478988223b044d3801f016e232c48f80af03f6106c2908dad0f1230ba208c423082109ce27682728823104400f87e5118214bc40c8d132239089e04782268fcb3b0429788170fea1f942908dad0c5202bc1e347e5803e104429788191a26205c6888d710f7724e47d288d48f432adc44645df8bbe0eda393c5ef0be6234a296c5bd0d1102464678091110d10462118411003e3b147bd8727114e13b428a852d0eeb205c6888d708e4f02dc2928a4f188e10ec33e8c2f12a607ec46a45df8bbe0b82208cec10bae143c762439d860a0e720c4c29d0311068610381a0878f10441e3425184a2286a23dc47b13a51c062a289f28db7144c3ba46cf863220ba135c31504d509e613c8d688d8f007c45a43bf8e4e0efa34fc20d20e90b4618f82d08bef155c2fb44d38aa6134a339c69f1c2d09ae085826a89f70a5427d464f85fe21422f0c30921ed1596187831111d5122618788e485cf0ba417388a2860f0c0c363875684e720547d285f509863d4a0b5c08f03f6414a019c16b006e00cc0e4424580522852121c20d05f20c6c19c818b091104ae0c5812a8353005c539913a82df360456881b88043156c2e3401f9d82149400f8021035205bc534824282df3b04010820d14ea0be418d86f90352062c00f85250bc2053c2b282ab140e007c76080210df206a417c820d063629d40c585e10a4a053c2b282ab04c20c1c056865503860c940cb88070c862ce4300856f0cf242ac0428de304e61a2c01e805900aa103c21b83711046082c3dd864f0fca05bc64c8c9d048a31922b2c6f9063608340c582f9167e15947e68b390f462822183c6f907a2190c18d820d03160be42f083070c020aac33c8e168bc326fc74482aa83533b0401086f9041a062c17c8525035212260a7839d9b4a027c53042438df20c6c10682f907a20fdc2cc8a290316402c0a786dd073a36920d4cec100420834292843b08360be418d81a3035230245f28de71bc6317402a90c68347062c82581a28353008476085250876083451241a3831629644c4418f8e823dec287848880d718f45364021816e01ac0d4818f03460e9c29280211371068e038806b816e063c0d48525004201aa0c7c1a91d82084c292818f14aa1e820c7c2130e86148418e8dbd0ed61db40d1902f029e063c12141f593be31e20d4cec10bc214940a781f51f6a106c33985bf035119ce05b85250876106c51289b91cbe014c5104653815e239a2f0c0b71d82084c20d8525087616d66238541815e229a244c34904cd07d605b81f4878f144c7bb426d993633dc64288211a0907d61e38ec105f209b471d858d03ea16a46de8653031e06f20fac26d0b1a38ec1e3801f1d8207d433984890ca615042e683a91449159634f82f90db5122617c831d20b618f42f08a710ad215941558f69028637a20faca7503e909b61368071074e0f1c2448dbd01723b04292814f0b7e43642d4801f0d1616d430685950d9e29da136c4891b7a02e4760852505f20f1c0a783190672436438084370cde1a7c0358a5b14c60d84030859904da28da380c68b088618347fe825f14b6298c0304489878e29d400f8ec10a4a07d42448a430e02053c038801f1d8216fc1d3849f0b6a440c53bc41b098233f4682871b1a051c06292814f0912) (q (ReplayFast.packedGroup 6 0x169c2d681d10762386c3f383131076273c2fd4473883218bc0fe86d68697137c282834b08e511de189847688f310c447d447783f6061c28980af083637ec3dc87b7097e204419844638de627021dec41b015e0ef4198445b852a4122137c4ef04dd116620d80af10450636216854f1fa1020e0c68082888f1bec70087390c7a1904357443f87da363c1a7886688772f1c5e4837f1785108e16285b88843017408942bba21a0aea150c2a106d509ae16284b882bb09ac085815c8823055476844098ab621921e7c7f1079e0722203c407088e180c30a86b30c8e11ba203cd4d088e141c362864908dd0f8619190b5080e3b8c16284090c8e0f842a544098d5a36a2203c5450c922762019c3090a1e3ea4019412d887e04b21e6c43f08b50f1e2e08b38875f191452486f71d1d0e9610981a903160c6c17c87e5148213243d186dd0c8627ea1c9c5c10c1a1a2a1afc707153d0c5e35a8fd684c7098c1b342bd8c82261a15dcf33037d0ade15789530559098e13182a08567062c18f8a0c8543165c6b681f083a316942d6835e817f0a7c37d90bd1c0207442ee80be81ef145418a86ed01ee12f4543427d8dc234ea13bc10b11f903de554810b01ed09be3ba90ec8113022445841619fa60582136c2f90fdd071e77981488347042c47c41858df638042e282a10c7a190446e84b082eb0eac2cf828902d70a14115811282c30c0c35e8a8505420894832415da00e1d52092c10b120d034e3228e011f7d02fe817864d0b321baa05ec29f1db50226292815309da02fc21185110a52206c3bf881d0f0e20643f880d30122149404480bd024a0bf418e87430876053c0ae8b6b15ca3dec2b586210bb2175417087690e5236642a48c5d04de28720aec2fd063a1d0c21d814f16d632145728f7b022a15ac31085d90baa0b8413e8768824b0bf443b814f15ca3dec0d0869b0ad6178c0928a491f121b6414787231b0a2342092c5e3016e04946c288c0824b05ac46884fb015e23140ba8c46817f024445a40bd8112024445a84230a222052044c0d3084613b429286c705f2144429488190fe2022405e80bf0876053c2878ae51ef611ec39488730bc602dc3b4880b188e18a40fc86d7104d02fe2928091029e2b947bd85e31b3207240428b14817b16fc0a7408985f2034c18e8423012214947628133024a0574044818b041a1be4208843b034604545f28c09144a1cbc03387a31bc6061402c826c8113034c0488ec50266049427686c70846144429488170fea0acc069831d02ba1b1c76280910266049405e85e9054a13b421185110a52207442388191a2614940fc843b016e334462388270bde1d2c333866b19fe1a6c2bc8f07036206b42588c1919260dc4044873a817b13b421185110a52205c3fa82b309da108c2888529103a1e1c40c8d130a4a10ec05b8c47104e09dc86080bd017e362446b415d8122034c7628133024a13b436384230a2214a440c87f105f20c743a18525038e05840c58d23041a1a7c0ae8673048e06dc2f180851502068c1e68ed30876289419d909482c3071c04880d31d8a04cc09284ed0d8e108c2888529102e1fd4292843b02c20ace49889c311d1058627686c70846144429488191a26205c3e287f5056e10842f789c305620acc3a588e70c3e1a6c0b088d8856f02dc2118827188d071e0698ec50266024409288bd09da1b1c21185110a52206468982b7218222a2092c4ed0d8e108c2888529102e1fd417c831d04261fbc14782bb016e0af409285e5038d0af605b8213063a21ac0e3c17f114e02bc0e390ba8577257c2d541258caa1b1c45e80b709da108c288852910361e3c40c8d13102e1fd4292873d14ba0ebc0578aa7188e42ec20485171dbe12dc1d2839b0c6e11e421f8c49188235cc09242b791e23eec497427789da108c288852910321fc42f78d7c83433dec28790b70ad61c047ee41758cde11ba0b0c3210e860bfc112813305c206347d8829f203a261488787fb00b6363209fc595039504f60c88952825737b485c810481b310a408240d39d8222fc76280d90846034c04888b5025604f47ec8c9515ca1a6c27c8e2d116504f604888b50996205c68888bb1f020ac415d84cb10321eb445c81a1114904ae06c8091116a132c40b8d111552108c069850f09da04ac7ec8c951f6e2b9434d813d21ce04fa09ec20d036207240748e2d149a2382095c8b50996205c6888aa90fea206421184ed0a2a04ac15e890282571d0445a82fb02660c6434e818b041a11642d78a41045622ec09e8629100e015c0bc84531389036604888b50996205c6888aa910361dfc40e878710321ffc21180d30a4a16fc5728f7b0d3604ac7ec8fc701b204fe476812f91fe03bc71640d9884613b487382a3114a07e433e8cd1011e036486a88b282572b9434d88b51a222aa417d8d2b1f120a3c09590c3120904ae17d8f8904220c6c7bd860915ca143c3a0813313f206442fe87410a460edc23184e881ef1bb424240d38a2a108c40a8091116a13b428a852b102e344455480f7025604bc4b280d31206241c4d488ec81a7259421184ed0a2a024445a852b102e1fd468888190546034c15e893081a7108c27685150a5620743c388191a26034c4d488a881a7062c18d82fb0266024429288f105de1d3c2f184010cf202140a1845905c202b411580d31e8e) (ReplayFast.packedGroup 6 0x104c2db8e011f560a8c37d90bd0c7a19dc338867509ae174422f8f910962125c78b8e31219e37e20e7c0af030e07ec16081ce88c7083c6a14445888a27c437289d688bf3c3c37a86d50bfe15c426644598c821a2211ac511046a13ac3528e8521bd0e2627a838888ab1d7423142bb9e6a0aea1e6c4f50799111623a86f2831f0c140c742b3826a0aca209c53f0e01020e04b8082881b1fac039418f8266063a1a4c74506910ec68a085f506a10e4647886db11e90e2635388091baa117a1c3c59b1cf90c1e21687b285a31b8416842f38a1e3dec2fe830684ff089c44288ca84e3356479c41cb80aa42020c8ccbd0902333a09ec137027905ee2738191039505267b0868080df14940a9806f00960224292869f041a0ec40a74123a1220722037c06f01110436292889281fb0c7c0bb8a2e81ef05e4517406f9d8201bc02582110b5201bc025827111763b1407b80fd08923e4c08684ef00de012c108831b05ee09c40918645148e416c289913f0f460a3c29586d91caa0b5440d81670efe3dd412e4123917e03dc228810d09de01bc118804b04e2145429588191a26048c468890505e644e418a81171f0e2a1c2ab85eb0c6a1032091c10d09de145429588171a223d6445540f7821a01bc025827101ee048c49b88d505e6272c4934123948e3b3a07bc10d09de01bc0258271077219543ae85150a56205c40c881d1036344468987ed0f1e052407b892311a224ac48282f322720c5408b869b1f0e2a1c2f185eb0c52160436c85f7114220c420d827f122a019c091845502f60e1a091c123025109fe108831b08621a142e185bd082505267ac88ff20c62312086c06f228222f2037c52502a622e4762827f029222f4277810d116a43b440c8d1300de2292086c4ef009616dc08686db11aa2314216862b0dcd09fe044858702930224292814f029203f40a98389066e204c13f84bd116909fe292849f04fd0e26292814f029211240a9804b201603f4222874307120e42222c52508b2054a1c8c8b5102612f21c4c505088a14841c483db07661b2c35b83910c8e20120a4c5250292054c0a784b90bae12ca25ec5110b9611e429544b98836124e29784799032344c21ec8b9097a22920a4c52502a63b3c025845906360bdc292843d044a0a7c0a786570a1a3e4c0a480f308f20a0c24986ea88f3076c0bb899288b316a421ec41b0a5e205c68883dd917e208445c43d787ae0f74340426f9e6609ba209ced71d1d0ec60c5839c8697341c67c8481190d0a96101894483eb00b488541d183ea074213fc071087a106c4f7426f807209720feccab210a30ba0c2c4310a5a17fc23c89da817f3bdc32b406b8c561b5a030c11900c1012e0448ec1114e012c0358587054a0bdc23a852503fa089405f81850696053c55f8f9304fe41ec4c886d9208e22fa0c2c525017e08940448587054a0bdc23a81850d862afc4c884b90db243b41d890470f4220620c2c525017e08940448587054a0bdc23a827f21da0ec440b8819156e34440c2826f111a3fec443426f844a0a947d3831905ee04cc6d28fb1169226420c2d0ed1032344c137893300de235205fc2f70e86061405f41fd914e07f4025434b8426269416790dd029d07f623a8115016e22ac08580af18490636490806f119901ae0448525082607f403584130a4a0a7c112907d029d01ae04484130a4a07f403584130a4a053c23a81150112450429280fd031a13bc87688a510320bcc689874d0e9e1a6c2f1834b09b212da0c6c907126a12fc46940f7920a03dc49b406b882601ac27790ed0982089417b8819053e2adc4098d130992063411284ef089237ac042869b2272233c1008458898311d408a84c1099302245be8ec4898313bc87688191a261304497806f11a1130627790ed1032344c26088cf118a042c14a8201090913060378903097f042c14a81fb090901ae20980890a4a01ac0fecb7d029d01ae409893100d6204c46981fd0892021422c448598d20cdc63c441388ea3b3a025c04b11690636209888680d724c4469818d1115012e76088a700d6012a048c6870d1216ec2ff406b890a02442c3806b0f8d12162db88be80d7128413f404b9d82229c035804a817317fc298406b914e02448a0806b14ce02e44d389368173007c05c82f309de144c2958817103a34443c38969090a127c6b88a4f122e07ec4dd40b9934e2352035c01f01224504292831d1b7a43c4314806b0982229445d84bf0171130628286cb069e356c07e814e897f0bcc4e588b2817311dc483404b9d8a012c00f84bf0172233c469855f11a90ec6498881f127102e629280b9016e0ec424f841b087a311c6808639149d12fe00f88a50a421d0c025813301220ec4222844901fa301c1ed83b30d9629b225ec06f11790ec61d882f30a261e54497896912410ec64988935124a07f41d8404b8bae142425e84eb003e012c467881f11a912f649086bf124d012e28485d70e92144c29588171a2235c44998937124e293c0fe804a897313bc278888a890b269c493441390fe01bc445427f89de13ac49240bf8aea3eac29d80bf09ba09fa206c6e90d55102e8a08088830b36f40c24049809215721efc3031f810ec6057804a83eb0f7c0fa41d1976e2f3408e8baa809710643178513046a205c40e87b10fea211c209840d0dae0734334840b0096))) (q (q (ReplayFast.packedGroup 6 0x2b04513866107c6110209bc137016609b4099912b14bd09b610682111ce20834136827d059204cc16b8de484fb29e4452808b026621f2136c211041a076c16b8137063609b47388d2f050509b6108820d1ce204d40998d4721e620b402680ff03a1095616c800104a9094e17c82131edd090e2b3856d0d1508d61628f62843f0e8c6e840f7863e1c2c07b401f803e25aa10bc01f133507ee00f898283cb017402783aa80470c4401141cf96723b5c0f941cd8ac63a620e0c7450e8e152a0cec5010501066e1918f44833307e40cc819b033a300a0dec5f31215061e5de8c9f01963012097c0c5185504ae06180c7019e2e7208bc117133e1a8c4ae41178d421a944b041078cda06f206bc8391269020e287813315ca3dec7ea807b010502ee5328dd50799022600f88b681071a447eb406f8a320a62035c47110ae216468887bf1f421d8a00fcec500de007c454404b841226ca00fc04b003e22d4250806b020e035c45d401f803e041c38788aa809701ac05d88b2803f01ac08380d71d82012c00f821105f642f445d406b9d82007c20588bc803f012c0448ec1003e041c28a84ef0a56206468982ef022e178c4d187490879007e45c806b003e3b0464a88bc803f01ac0418107085a14bc00f881d108e229410388bb0c56109c24f88ae8107041c216852f102e344445a827d117501ae45c842d0a5e205c688806b01060f72035c12b003e04bc45e842d1d82041c044850d1f6e439c2f181f900d504be216852f10321efc40b8d11020e04bc17588b3085a14bc40c87bf102e344407788bb1f060a6c3528fa0825f23344688f8301de0a6c35282b11f4104ae760810700de022402588b50e1e07042168187114a081c095812f11fe241c34d84eb109e342a095cec1009602240378ecf025622f20e0c8b500de022402589311242240c0958235125d04ae151850d0ec23edc85a85470a8a1bf40bc812b0d8106864398288831b07944df412b845604aa0c3c3050316369404f820d036e15bc4de412b85120c7c28787410266020c2928483089e04ac4fb81c882ff027c129861b080104360c5831f137e2ce4107818b063e26fc231817910a218040dc404b914e3b144d3804a81af13bc28a877c8097020c02588f7021a24e427780bb124e035c46a81fb02fe22d410f849f122d05fe04180bb124e13bc2638937095a087c48b40d7810602ec493808901ae14943638a2b136e054c52789170426019c1ae89ad17423844621410d8112043406bc08312fe035c083c083117d035e35f88a681a7068c45a40839d82034c041818b041a1494044814f073a1be2041c10701a6020c29280d702fe11ec0a7417f80de05fa06bc06f020e3b140c385d715ca106c45a869b0112035c297881b0efe23cc27d88ec830f041c037808302ff0e44461410781a6020c04481071d8a175c5728f7b07c2295445a869b0c06106c06b811502fe23444978a13120a081c148848482ff14bc40d877f01a60a6c27d8723025e1b641e48946820f022406985250486020c083842d0925041e0c385b7116a020c49884ef08f243b206bc5d701a611ec29284070965034e06b88a701a60bf4041808900de295408385e311e211cc46140d781a6022428590b70d360eec2908a5505fa020c06b8c95116a277408a817f083604ba0bfc291021621cc63c40d78462022406b80d305fa041c30a86030bc62954041821710160aac23786290832117c36b40d7810622e2069c04b11520224041852501ae007c45a817f117a13bc177871f21da2064689874f0bc622e4216814f013e22cc4538525016e125c3b880af01a505fe06b801f116a144404480830a4a22f427782ef0e3e05fc26390ed013e068440b842d0fea41042f1892311ce194c3b8862f1355035e04181870b6e22d428880d709de1c7c87688191a260704183818d11820804460821f095a23220e0c0831242149405b88270836422462340d7830e16dc45a8719039e234c4748207085a14bc40e88470f0e205c3fa87b1015e18bc1f4847308ee035c0e686690bda01940e041cf810624c20c3c083030e0684216861d0db623420d0c92f1f7621b44088780830f020c498842d0a5e20646898083087905fe17684c71111034e1e98c4681070c742928ec5039e104c2db818701a621ac05b811502fe02244a780830961061e76281cf05f60c742098187149219141088fa31f120ebc378872d0326152c341860b0111061e76281cf0b6e22d417d81a100de1494044826d1152229c08a80b7030e22aa136c4470581073e20581cf1d8a007c13682130a4a02246d28613135a3c6c3458431096d073e0378ec5039e0bec7c482ab039e291c0448211149214943818185096d073e03780b7039e229c04483bd1b7a3ed431488c308ee23b20e7c31d064e36f47da85210c521dac36c84b90e7a0bbc38e88e7120a234420d81ce89730c9c49a84b9097b02bc47444b99b7a01bc05b829b055630fa193c0b7116a022425e84bf064e10c425c44bf91d2131c32944bd81120ef61de80af0973106c62343bd88620c9e29284b686270a5c193421f80ce0ef20e7c21f0626073a24bc4ad19e9117e100820712750cc60278112830f087c189810b117a172c452873d05de02bc198818714fe1f22223ce01054642f433a84468107020c4a78da51ace0d9c51642c1863a) (ReplayFast.packedGroup 6 0x229c51a88be87d302240a5887c844f084c45883e3044e029c10880b70a8202241f48b8d080e10545fa4407886a01c21f4c541016e089c053841517ea10d403343e3829602221f0c07102e90f761b68174856318fc15843d388d205d21e4c42f1b7d04fe09f876c878b29ac45c43c392f208044a5426d8a3209b21b8c3710b650d1e1b88346868b0dc41a24383870622ba1dec41f115d0eee20b88ae870b10ac4574381870222ba1bfc37f115d0dee1bd88ae86f30de4457437786ee22ba1bac375115d0dce1b988ae86930e14457431385c60c4a179c20f05e5012614f804885b7083c1a442758cea0b6a03bc37900ed09ce13a8272839b19b40e642558596095210fc567043d06ce0d9808887633e7404442f3863e2142158c1c11dd90a5e14b829312a90a8e24186d084eb12944754187993e328c32f8ca082bf35543cc8752829f15a4792413583160be418d82e0825f177c274406780ce22ba095c7fd079a1a8427a82b1100221a43a640ff826a03fa061c12b018604bc5de40c9818e2e62041c18701923d6a03dc1751d5e1a22025d099054641645f9403f8a0209d4299830915ca1cc403d803f072a16442e382f301060e542c88daf13ea0daa01fcae50e623dec0a5850104ea14cc29b874102be128c1d483bb116a1a6c4328ec908221d9c456803f117e2a2c45d403f80960c442e485450a8e279c10483b1029e00fa1ddcf7b0cf616f41798151055e2f3466880cf194d057e03d819f0a6e22bc038815e80f72b947bd83090a661d04236846700f636ba13ec8af02a20abc038827c87630a643e78150875f0a7409343ab8b3e164c0ba43a384fa22ba1cec3c51f790a066ed828106a90d761ae88ae8723090c1ac43338c160ccc2ff433d8a5a0dba199c1c121c50c1e22585fe857b30540668cce8193033c0648c0e854703140608b9084fb0c1c7e48bc306f632c20fdc0c7019a2fca0e3c24306ad068602e8eb8831b0aac60583c1181d05d61d5827d115d0586349818c82bb0cf4457414f8a321b847d641418602071a035c29b0dc214640354123862a048a09dc61309b5048e14a86e308b63eb442c84bb20ad01d62f984250d5100ce044803300ea1cd400a40e386d2002c006858480eb0534019807501123e740a582a6806700cc070c537011100ce04484ab095e00cc36483b1029900ce03a86550112129408a84af00e23dcc7ce82bd0e821c64071883f029a04cc1848ae500663f7439885770d12085409d80e11aea22bc091806719262ee421d8bdf176615541c8413b80e20fd44578123883e019c022843a81c701d404484ab094a3dcc7ce87592282052c08a80a700e6038c4cc895b131a263c0ae896681c702ac07180eb9156042c45a40e38dde3142045c423034101d61d7860f0c22022c15e86090bfa2d2403a81611fba16ec07181c92246048c572814b094a1cd429b811301d5038e0b083af0c22022c30485fd00ea3f742dd812302962d2415e80e3094a14dc6f880eb8d120a240bc821481c70ebc045860915ca1ab4414408b80ea12ac0b08073075e18242fe80750282183c30884ab169205840a78ff5014e12bc252910d00e204ec87383330a6e038c13e808b01d62ff2071ca2305120a1402e80e30225053e1d18211029905061d785fd0c22183c81883a28277178c03880a700e604ec0558bfb1746019c045413b8282256c447895d027625620a0c29712e2224449f8973028225d203ac14f075e054c15186090bfa2d24873867b0e721ab47eb875102c2184433e8333192a0bf430782bd00ea048c8378175094e0e742cf827d03f50e763c485a082eb05d425842bd81120af433687311d850af6268839d057a19c45738f7304290af61dd84a5095e1ab435c8ea3073a12ac7b9875f0d16152c307910d057a0ef44a6898b12fa1eac4a043bd80e209f21ddc66f075f3dec23e80888747439c0a6408b8116226a1cec6b910bd0d4e24e8352872320dc7414049844a0c6402440bd85ee02f21a6c0591d710c9e4788327141e1a9c501434987262ce4522408181020b82091c3090d76174c4fa81228687083c6b143419422282c4f040f1915203c443e433f8a862182193c6a30d4a28120ccc1991915022e0cb82270116227a192c56102b5057e0af8343067e2f5a183ccb3197a0ddc5e342fb8eae35541a4861685eb0c14869411b990e2fa408d8c5e85db37bc1768cdb0cbe3352176cdef05da196c66942ed8cb237ba175c619069a37fa16dce611d9612bc3fc42d7872e3aaa14cc29912f50b1651789808583097411282ac84fb09f431983410ef10aae65b8cc90786304a13bc27712310a6614e88a2850315c43ad427d8c6609f41c0837317b509f65e9837b19c909ce1b38f710b2e2132136c6e1062221ea0d9c5010365092e22a844513d9082e6d88e6d05b906e67ce8fc7020906a614e882482d3045c06b415f80c614dc17a8342826f32646328481193904d639388cb0be2247207fc27312350276085890280af09b4164831b067209b400b85e305b604d4164831b03860c9409b8197035244ec0dc809d20f23bfc2938a8100aa015c02c80ff12ca057c1258169155e2acc55d8af70f4e1ef410586550cc22194560416994a2046c56f40ffa276027400b85e305b60b240dc81350266138c0e190ab1de205a407f85f90a9a02ac00b8aaf1566)) (q (ReplayFast.packedGroup 6 0xb64141406b81120f8c157806b02660c1404f827507660a2438283b102a214dc15e43b38112027c099818b063e0c144df85950c0e14dc21f438783163dfc69a427581120abc18f818b03ee20ac1c380df1bda345c7a383b504ea0f2400e438781120c7c144828305b201ec1c98387076214dc2358090876312a40444393893a0222035c08907c60abc099818b063e0c144df8e4f073a0e4c14182d900f60ec424e80e900d622d21d8c08907c60544157830507662d343d48ef107610ece04483e302a20abc0e68e990ada0ec62548071074b10e4155439d88c62ce43068720872702246f6870507c6054415783930b9e14dc23582aa872702242548dec80d702247e1806a84bb0bdc12e438d855a329a09ad0371d3e1a2a014c02902690bbe02c807e80d722ec45488bd117e0bbc351806a819303245d6424381a20532048c24301210dc629b817486bb0e9437c42e785ce194a1a3c18b142e07b20abc55502ad0cd602c817484df09bc1ac414b95c6052a097c081025d038e071854706cd0ca61c283bd123502460488cec864f32cc65e8377178d0b9e25e8a4b1a5a22ca16dcde300fe0fc2134c58904d10b2e35187d885930574676420589ea0812160c2c1055d0af614b8bcd19a20dec1a48cc5071a3362158cced17ca0e0c67e42ab85620aac1c0837f17910ac66598bc70706331a155cbc3069232d214bcbcd19760e04668429399060e0463e41a9917606a445f428585d20ca2131c9391f2e24d212bcda31aba0a12123cf711d463d3469c424384860dcc1bd8bd684872f741c08ce6842f3a8c7b8876e837b231c0de890c81030204274415fa10e096c88185cc82ab151c29f815502bd08467ea8e0c840708444ca41fb811a24b20c6c2ab073a063209fc13f0ed5054e06885ce8297157424c86ea824f019c09340d986023b1a048cbe506ee33da03dc18b063e1f3c06c4045841a0c6c0c582f907a21e8c02b90f31a6a06dc1238f7c80870b0c72d402587f20fec61c4023886a022200fcb3f0219004e009802307de054a009c1530026024400f80451cbe009402140458046011400f804d004612bc04888b500260a6403d401f8046128c011801f008b12bc156401f8026008c00f84af116a0a640224013804612bc1568013003e0a6466840918946008a009c21700260c8c0c581f90295004e01184a901223a442a084af055a0a640098c34812302dc1e1407b8e22023461e80c7199d0116388808d199d010e14c82ad116a1c4404682bc80270a641568013003f010c00f80228087033c5e64013819a004c011401f803e12bc14c4025895e008a009c3a907420e5c01281fb18163034608882b009a38e42a980130056300c5fd804310621f743cd834701de425a012c39707420ea406390791cbe30c46198c3704e215f43328553183a00947728370804707e403880450122019c10183c300f6008c0418bc71e6a2f0c1bf837317923c2c5e2402380460ef412b402384860ab415383b10122019c022897300460b9c318889484af01c4101806717c9008e12182ad00f6011403880230669090e153808900f601c4101809100ce0c0442d83bb17a222c40ae88b280f70224038820307860244033804503f212ac1568083178e0e141de891b093a090c5e1807b0fc20dcc5e2424384863922101c537086e02460a983cd223607e4022807108660244153808303d7027c0a64091886607e409d91530b1a02442e682ad0c0902460fc843322a604ec2c6807107860e4c80d910103d60ac2022c04504060a4c038801f008a080c21983c305320a4414781f921fa098c048854304523ce4164853304ad024604883c7082d095e219825709be0ecc14b85bb0b821cac34c854a852f139426f843300f60f9426d425789fe102c12b42638e621ac420b425784b6095c06e82cb08c9080e1938299003e129445a806700e207e413183bb06ba14dc5ec4045808a0ef4033820305320a4400f828f00e212ac88b897502ba14dc5e84293803e0a6410189630866129445a810b00e20f0c0338a51176e0a5c424420383fe080c104801f0526406c49e894912da14dc14bc29905220bfc0c5806700e207e41e18be505b60ef4744804503d6454a148c29712c60a444ab441780f61a241218b38819303245d9440780c60f0a1f7c435079b22b410488b8878707e45124317862e06ca1a7c35f0c7a212a11ac6890d1604ec751910d02e9085e10b84fd21f900b65718174805300a4016823486831a5c386432793ce0f0a152c32704122722108c34104221b844f14217842e081c104893e842f0a944bc408d85a225bc37689b4806700d40ba4023806607e410181ff042e250c4a8899f112e3efc4d08023010a0234604843313190cd64ba8209133909d628e8c0684d3011c134885484e3050c7ef4227800a0d5a109c33f04e108463728340829734c480840ed848634fa057c10b015d034606882110a8102be05788d881a302240a58227011210cc27f9141042608440fc84070e860c746d882dd066a09d433886410c7a135445280ed05c21a5c2a5834f1166034445e434f88661274254834f00e21f5c0ba40d181a221f2076ceeb19220fba068c0d116ba03b40338793095e128c40088bb079a22d2209c115090637c431d4411821622aa203c2130422101c452440b95d63acc81b87c2880f) (ReplayFast.packedGroup 6 0x1565958a3306ee2ca2020c089063e140c182803d20de00440c58133085201ec229803b006e06fc29b9039055500f6044803d13ea0f8c008805f001a01040b184a901150106044803d095627d201ec01100a2016c1f18177054e0742004c08900220f8c1828503001236bc6d282f5007a128c252853706a609f201ecd5300be294a004c089001212744fa40098112002400883e3060a140c099906f08a600ec10781d9094a02240c582af005a08bc0bc849d020a362c01b81bf1da20544251805480770c140c5838701f61032016c2af03160b840a88b3280130224008830502660024006844d01ea037c01d84a3005900ee044851d0b3a167c24d402d8306007403d40218a6e00b200cc2ef09d100460448537007a00ec1f183050316004401087e9055203546d2804101120aa4251801881ab00ec1f1802105521fa4008803d1c9e020a020c16f052d008600880410042062c182809f010b06dc01b8386804302240c58041007212ac4fa84a507c612bc008803d00420c1404880891afe0db411a88331c9e34d2020c0890076129408a84af0956004401e8da500821cdc11a83292191010604484a5003304540e84011811200f401d83e3054e0044252811503a2022401d8011095e12ac1f18291054e00f40c589f5007200641554039811212bc255830504ea00e404f89c68033022425284af1c5235fc04840118112006401d820f0022173c1f184a905220a9c01e8eb5182d0066044803b041e00442e784a3022a0f8c153803d03a1004604483e300760a44153803d002212a415e401181120f8c01d8291054e083c01e8021060a062c0cb81c30032000477881ad03560fb46d7818d13ea0fcc01b891b00220bb40f084288033189c0b48c8f1796335c64b8019080628e201ec089004200ec18281970a0604cc038909d1ff241bc25784a3074e12a41cb83a1075200f402688b51cc6189c6d780850356309c02089e90e2101060e18040810b0224182850300e212a47318021095e189c1f184a3116a41bc026803d07520e841cb83a700763fe40c581970386412c0428323184e1c44020408581120aa43f483051b5e06d4345808518ce061c04e40858c4e0a9463a8ccd19ba198c04e4041869604dc2bf81710f4a1e6c0f4815718b608e46794021807601040108085015b02b40444085811209141f182a90fd20c140b98f73116a02140388069095227d42c58dae810b1c4408a808518ee32940d182090139021608a824b040609441048c6680430f8c020817f0042022409980850952067c01f8371011102160448085011714dc13e40218112008402083050a06022c2548fd50ead022e04483e30042128c020830502e600ec32882a90fd2022c0fd80131949022e1f18021008200ec1c782a90fd2062c7bd818f0362077c0254021811200ec1f1804105521fa40bf8f73010a022c01083a48117022404282a90fd23dcc2c883a4810b0224182819f159e0a0202ac537055501061e18089008206742a2817f1f8e1d042818133094a14cc0714041811205fc7e3819f1f1a3dcc257873108720f8201dc08903160c7c020817f00763f1c0ce819f00aa091487981f70b1a165c1b84055811200ec020819d0dfa3f1c7bd82b3063e0c140c5850303721b4c6d781b103da0154045403b81120104159831f0266062c2d783e3060a021406a8daf08a6015438b81b100750356044831f0266062c020808505663dcc182850301aa10240fb8f47093a0bea06ac08500820f8c0a882af03160c7c06a80890e0a14dc0b684a90555035604483050a0604cc17d40858112010418f83050316140c099808505ea03ec17d4085811201047b983e3055e0a242c7818b063e0c142818085105609940fb408581120c1428181330a6e3e2c0c782fb0b360f4a020c08900820f8c0428151055e0c146d780930a060bd409980d502fa2734384417d81120c140208daf02660f8c28182f501260214157815101aa022409983050b5608ac28f874303160c7c4df83e30a6e3f0c0a3844f0952118410b827c81ab02240c5831f137e2ccc170822b01aa05f46928f47179a30fc29b80c519a105f618f828903a21c3441583b281ab02244e681d1015b128c0384085811212940448305008236946d7808503160c7c1f1824702fa42ac0fc820f0b460aec1e380d5015a07dc31488ad117219a44228d131162192c45e417d82fa07340f743c79162109445c43c3895e022215dc7851a2622c445688bd0c9622e2123c089048e12bc0384247860a01046d2818b048e09d604484ab095e0aea123c08900820c146d78537011205d4257827500b2091a13ac31f060a062c099845304560074170406b83de0d340f64041811201040358005005600e413a839d0e6e14dc257836902e90e76252808884eb022401c802b04ea12942414275800a0a2473386fd04bf022429b872b095e0f72035c31f060a04cc035825f04e901ae044830502660e740358040873b0224020831f09560b646f6872f05190986255808884bf0224255804080d712ac03d4041811204cc0c5831f060a26fc13083e3032e01ac003800501f6026401b802b00720e740df80410c3202cc0fb8ed304be0dc2020c627055e20cc0a88ed102d2325c6478cb91796335c2bf8040876716540fb406b87c60abc18f8305026601ac13ac07b1bda)))) (q (q (ReplayFast.packedGroup 6 0x30d2011c0550126008405580c901d6008c81b8fb301f205b2064c16300f6182c30981bf042a43f414c838c8047008c0558041060204cc042805501260ec40b1802101d6085406481b7007e1162064c07b0e86400c7078f6101921c4c190884b044a19fc11340eb804602140b18055012601ec1d8802101ce18340df811505320ab405b80eb0ca612f44598a4b05ce08cc18788d881d7308461a80d7882a09da064c0fb02e20ab489240ab80aa0532040ca131255015606880ab0bca0bdc04c86410c7a024c2f1801702ae0c740b1807b0e8600840428055027e1c4c16a8695010204bc309819481570f8c1d880ab07620f8c039802101aa024c0ab81cd02d23182049c07b0126170c0df83b102c6008404288b5022a0324147829901a203540ab835b077e02dc5378a130ca6035c61140c980f6024c2e181bf010a04540b180210046195407580c9055a31c4637839f075231ac5d780cf0ab2006c1e08c67068a19d410a87df18e6065c54840c981d601ec04985c3037e021408a81630046034405b83a90192101c2a08c1e81d7021403d80930b8606fc075409382c6008c1238093016e051c02583a107da063429e88de835f0fec610414780461a2c0108147034b0a7445d414781a222b2072c4cf018203145cb409380461a2c0688163042a091c011868b010a0344340807b0762058c3a1802101ce06ac0d7821f0266010404f80b71e62051c049800d1f5e113c07d81710d220a64185912505ce05a461d40938082027c04981a520de114c07281d0848f0a3c011868b01a20ec401082af055a022407d86d9115a22cc45e84571175090e22b88b2844f3ebc097421f8046090c34541498c860522108c02104220f7c0e1420d8aca34b4473893703fe0a12102c7110b2a1c3434b828283d30ec445941b7862e02220d1c29d0409042e2bd85b110e2011a010c0e100421cdc1e1839d04c2042c13481a319fa2f941c1822719d9068e0cf82270239067e1c0837f17d104765eb834919e1042e01083c301c21cdc10f406d842e374c1f0402181c20f0c038839d0786008489e81b70121008610681b707860e74130825f02ea0aac57188b522ca07a408e811f0216091c1b48f71034600340028fdf04e200841448739033e06e4459847f1212241c34d83ad07761cfc27a8a3d00d9097e1ce82d7078606dc1f0420d81c2083204ec09d12510836139825f07860e7410681b704c23dc4571828904ee22cc1de82c884e708341e1916484d30e7416b4265990a0dfc643425f87860e7410681b704be0b5c07081e8841b0f0c0db80e1041a024210fc071042d06de10681b701c209941e18216836f0984714821f036e0742132c39d04c20f0c113425f873a0f0c89e424787ea2e941bf8ba8841b0f0c03841f783ee32020dbc39d09060f0c1309113048d000600082f90636015c106818b0f4616340db90ab020e3fa41e18ed2836f062c106831b12ca1a7c7698672800302dc87989ff05f208340c581b7000210042f1831b1a4e1a7a123c0e1045d08ee123823b197a0d2465f423b90f20dec663422f845e45947458216845f4594117823b06e60dfc67c422fa2ca33b41178cfc83d307a41498383069231ea125c3b101c2019c1dd8840842f097c10b824b06f62fa212fccfd19ee21e45f2424b86f2085a123cbc7178a0de45e4424580e2096c0a882bc847733b4673837919e108e60c688ca81630b4c058820a846b0abc0a88326845f0dd467b422b8ace44f46bc800507260d5a101c71b0405089e1b483670a7e089a10bccf906922f72105c2af145e0ab2101c68d04d1040e01e810283f735b41a3418382fe060c79e41f798fe0dcc642411b80c643241a4811a83e3054415782aa83d32ecc5d8837f176907362b58d588387440c72e40899aae02220dfc34f011100fe01f808883731f0c04441b586be022209dc13b0111068e1398088833f06e4044419d85d602220cdc8530111063e26d8088830f082c0444183833602220bfc84d011105f641a808882e705cc044417990b602220b8cf45011105b611d808882c713f4044415785ba022200ac015011104de6d7808881f72a7c04440f595ce0222073cf730111038e70e808881bf37fc04440d58eb2022204ccdb10111022e28e8088810b128c044407b8a3e022202dc42f0111015629a80888083140c044403d8a02022201dc4ff011100e62998088806f39f46ae81f0805b022427f858d1c7614c43264021804200b45f1837f17cd00b61c1838119f500866778bd5069233aa008c0891c521e0c88940098112140c099818b060a0f8c008803d20de00246d78da505ea114c010831f04560b8427080e71666054404484af0039008604481830a7e14dc1d5835509520d62004c08900420f8c00482af007a140c182906f031600b418f842908a614dc0a88c16805b00841f1803d060a00440c581330306151c7a48d751c9e0212010c3e300120c1409982d905a600b2004c0890a060c1401e906f001200440c58037095e00e439b8020806f022400883e300820a440bc831f001200f46f88503060a41bc0c584ab095e00e401b82d904be0a1a01bc08900220024571831f0a060c1401e906f031604cc03d8429013200dc01d81bf0a6e40e40ba40418112140c182803d20de0024008818b095612bc01c8ae300aa01040c185370755) (q (ReplayFast.packedGroup 6 0x8c4d781330d020f5c305902d20da01da030c023135e174c0108061010a22d40fc80dc80c30384025809b0042016401189af00c23be4575808880c3065c727809b0496008c84685d3135e0384030889d0e660ab412280bf0c4d018612580e100c2091471181c3011101860cb8023055a0abc4e6806101f9012e010802300b242340fc85d3135e024c180807b02da03a4025828f055a05dc06080fd0db2018c042848f1459018e0118163116a037c03180b881bf038402940c1855a03840878ebb00a7030407284cf01962e82025c24b0046058c0258299063e05dc1e58d8d044a043c109404b81c2012c07080710742014c06f86710049024e01080e1055e0544049804a8217008c1478f99053103760118163115a0b940d4407781c206dc12d807680b3008402c8023204243cc4d7804101c2092c085811b1df2444c10882db07da06dc06e824482370384340410b80b2408407086810496008401181d500b2077c2e98133073e16f401d85c301be07040a282b71d1204ba02cc02303b6077c810867b007234c40708059010a039e117801a80b3038412580211a621ddc0208197231201640ba83e707b203841258041026603242748faf04160a2414c8c16819307145b6405985de01641c58de307d5024e0498070818303945fb407b80820502011c0c10042008c073807b1226030401080e700f603040a680c90ba600840118939041a092c49340e7834a22b203dc07b0182053406485d30042008c456851b01ce042c15a88e90c7207fc3ce410b901e18e447440e7841a092c459407b80f603040a680c90ba600840118a4f07fa0ffc25e8a4b01ce0ba43b240c9818602dc07085b481871054458407b80f6008401180c1016e03846238085149e194c45a91011516292a03dc0b70a820322011c0c12036364c05b8743004600840cb8dbd02160464246817f1d36063406080e1004602dc01081971b7a042c08c817f05320ab4038807b055619d4061407b804602dc06080e11b2601ec01081971b7a042c08c817f1d3600140b882cf058619043a1901b091a092c1838f29038e3a74773410b85320ab4011807101c206ec01283a30c823912064c0e100e20eec0338b9e8183030406880b701c202140388a2481830f8c05b819701a2038451289b907522e6c09d9008816b22b454588be8157038409a8137029e464479240a9826e05b4157826a813b107404e40a1a14e069c74f40898562067c08e407782a200960128cbd0156332a012c02501923302026c07101c2006e016801b0b46085c026808917ca0dfc5eb85a3042e008403b84b508ea123c5f78d6d06d62eec711820317d902260168383069233b408c8d05011202a46814089869201dc01084b508ea35b41018c9a80ef0e4c1b3404d8036168c10b802d0a7e01341c1834919da0a2c08d404d8b46085c2cd859f0b2e00745f28a5117d62eec5f7837f0cb62f5c0268bed0aa21c6c085404d8a7e151c01084691faa1b3425a8351007a02241ec848c8037006c023c3bb17c9006e1dd8cfd003638a4864401b81220464682913d072635b464d8d7919da006c016811f2192011c14b89f50f4a3c6c118879b064a324a016c02d01c23212017c07b109500b60168c7f009a00bc03b8c8106f6424c5db4077805e0134016822b18fd00be026802d18fe321c1a48379176e00bc640404d805a07cc63f402d805a013419d840f070207dc1cc8bb6805b02845db804d072a32041fc8c8900ee0cec20783fb184a00b40678c68805b19d40f1802c81430ea40264077824201341d48071024101362078265009a04841cb804d024232041e3865502620fe41fd8c01191230940668c6903c63a42026c40f04ca321c19d80a118020fb40dc80cb019a03041da8bb718d230948198397009a02d46318c8103b601dc63240a1883a04c2018c031226e02820adc04d066904c62078265190e0cec0ad83b9010a04c45db817500360314612834d191215e42694131881e04c4132415b881e09940908131872e32041fd9079184904865db80cb1802033c63480c5184a04c463185611bce314c00d8381004202141d883c70242008c0688415116a0d143f1877b02b603bc11b89fd140209b44f241f387422edc1c58c810736321406280cf184a31a41fc9021191107ae07083e0839b1a3c07141bf89c61a620ddc299055a08ea0d7c0e1012100ee070839f0075065e0108196807700842de85c3007506460dd88b502c606fc34081e1040a0a2414c81cd032206bc6374191890206441fd8c3c839b31b41288cc2837f058c2ff86710b421e7c7cc8710837707ac10e40b982521e2c3c78d110faa02e44878263065a24da05cc1290f16344412580b9025722cc488812b122502e612580210486098a01dc03b0a9602e42e441b7a256050c0a282c08033022c02e849500320a820ccc4910229065e12584b4832b0384420418d8016176a0a3c34303e63f6c16380a5026d04fe0dd8199047103ae1f383b11c95024e01081510762398c0a681c9004203ea02acf6120061c32011c02100aa008c157809281cf194c14e8a4a8127058c07580b7012619c4011802100aa05441d8812f01ce43f42a08c2a825f054407dc62702d2337a075c0550126058c07d82150c2603aa07dc07b1096008c010805502a2004c65340c987fe30ca055c3f9080a) (ReplayFast.packedGroup 6 0x2202fc15d01c233b202ec00103050166042804c80ab015410b911f0121015602684910015012e005804d092203840364045807a055200dc31f00350016010800480230e7c00840438042054a020c001079900fe00083c4807700840e640378042038a01ac001117100ce00089b0804b000444c40238002087200fc0010b9d0076000821a80371a3c0b040198042061a009c0011265003e12781b2801b000448d400b804212d2003c11503d20132002c711000a02040038901052a338419b8caf01c2341406380cf019a31345f790791835001e2088005822a00b2000c0e10046058c00280d10636002c00382f902761f040c586f90fe6454c4cb8001012e07b41298107030a0214179824d047e028438881be800f0014068800d07c603845cd8006801b001406883e301c200348958de31449002e0058023000a0c6c1f180d1014e028c0c586f906ba01148398de303d9003600280d101c23022005c00501a20384604800501a20384003cd31137100160a6802301c204cc0208019000a01c40058007041e062c0048b3f02de00840cb800f03f6124400682cd05a6042c1b282b70b9a0aaa007c02300320014038800b000e083c0c5816f035d003604581fb090e0a84169801280170c04184800507760384010824b055e054431381691999001e00c800500e203840039091026e3c84048819700e20384248801a800f0014038801900460384010824b032e05e40038de3001635b474d8d79023212443cf8d3900c20ab4155400b800a0064125817900420eec038813301c208d40ba8e9f1c9e00fc0e182c102bd001e0028019049605e403880e1026e02440028197004201c400c802301c20dac6bc8491029207c457280f701f203cc70f8058800b003400280210046001c107836100150036010800d055a0abc11283010046001c107800500320104042836f1ac2160c0318420801b0014010800d010a003a009c07f09d1003e011831f1aba003c8c481a10f3e095a007cd5d00460c7c0b182c51be6166c1a0400d800a008400c802302c6038414c80850ca2066445a808d199e035c63b4007800a008c003800d000a0084011816300ba0d8c02f8361006e004c18f820505890036002802100460ab418f800d00be0d8403588b5031601da006c0050046001e0708085067900160108019008204cc0118085001a001400e800f004a0abc180906f000e378c01a803b003d001e18080e10a5a01040a08449000e04f40258033038100d60108025055e0c0400780ab004602140068133003a089471b8041000a41bc070852d0032378c01d8ef3076e0294160803502ea00e42e18691039d00ee070852d02c63f6c09e81c101da00ce2e18174804b008c070800f0a5a0084042800d000a0094006801d006600ec45a8023001201da01dc13306023c3c6f8841304aa3cda012c02301c2003c2968021010a00740b1833f1cde0d040e080250602193c79c40258042008c0b1808501c2003c2968e6f15ca0d04386833f003a00340028019026600240a8816500aa1a1c34580251be6079c4df8145073e04fa012c041004646240898df11ad6010c845400f8042021400e800d000a0064011816301c2083c01d800f055e054401281dd00660814241811300d2448c690403382d60b12007c023041e007400680190082058c070830120de003c019811300c737c48454033844a0c04099802301c20b140ee80c91ae9003e1808133067e003c779807b0f1a029429c8032801f001c007817a80770084042801d001a001400c81330046058c07090f30eee34c40ea81db2312378c16280a9067e00ec15782411ca60924224824f04de02c40ba403ba06a092c082401d916a0064011816301c20ab414c8711011a22c420a8cce801b04cc01180e105860b3c169831f056e0a6400981df03c20092002c023000a083c0428021001701dc45a400580460084042801302ee0064005803b0c7e0edc070852d02c6092c002801d0589001600c80050096008c0108085002605dc006800b026603848c4833103ca010c2e1810d2122110a025c0e10721004e45a802302c60ab414c81150e22004c652825118cd00ee01180e10a5a00140058085004200640b18687152a00ec7e28063055a0a64747804b0106062c38a406382ee07bc16a8193051a007601c801c8077462424181cb1be2051a00ec04102660cfc6e7401980c602b40318085004600ec01080630116010409980e1003a02240268019091602441f28e450c861a1a044c0e101cd01de0118163223602d445d4063807603840318077011234c475b81fc811300ec0c780e11812289404a80eb02b602ca03bc023135e446a031c023135e446c070803b032e0e7c1ca8e03178207f403191890cda0fb47278c5480c732ac65683f919510186011828f1be60a6201dc0390075016614c82aa809703841568299004900ee025809b049600840118059211a04cc070814500c2077474b81d903a6018c33d8e2b1fe6139415b82e104f201341ca803b004a3a240a84063808204cc070868107ae0bc41d5817506662172030c04b01c2051404d824b004201642e980230266058c0308071074201a47188e031d6e0214031867103ae07847f984e5056e0b841028289032208a414c80fa80c73adc701804b013601a407080411c9e092c01080590ba6))) (q (q (ReplayFast.packedGroup 6 0x19c454812d011d003600380111755002e1f4800280130024001800b066e22cc1be800700222e8c0708c57019603145fd8de31839002e004800b0006001c12c80bd0ae60a7c12a822505ee0f8c00880f50d6a06b400680130d9e348484d8078802700443da8d20801b008418c807d00ae3a02004c003000e00441478009001a003c17b8edb001603d40d6841303a1003e031829b11510036031829b11520a3c003800305ee096476d8573010a010c025400b80c6000c45983e3002d00261478003063219742d48063053622cc00183e311021e5c47a4007800e002403983b1000e002400582a30099002e0038009072601ca004c3e30005001e00183e30012001c1d8800b001e22cc00b806280170024003800307623f7c6f8800b001a00c2005c0210012001c005805b00060bdc1d88fdf1be2004400980150aba26442d48049234a09ec0ed8a1e802b008417b800502ae00dc72a803b0d2e3ce2009cfdf1be20034001400b8006002400383b11fbe37c400680210012001c1d887cd00063f7c6f8800b01aa004c00a400d8d3e01240064013808a001473789908017004413f809b01122ffc5ca811f1825001e010800b08d6007c001800b08a207ac0a58006801300840318011010a019c00f8035007e0022008c0710762000c0088071002600640ab801b04b20214002401b80c6000c00880151166004c1f1801a8033018c45980030022005400983e30032006e08b80f118c100660108013015a004400182f704b2001401b85491caa02642a38697201a07d412e882b02ce0fdc046401790fa1e5c45e4013a13a004c001401180e20214008401380560f8c080401180e20ec40108003002600ec18c868f00220bdc00b855d053e467c04c80db0671005e0018013002200ec0278ebb1c7202f2008c0211faa0042009c0ad1d520084009800302ae02b400283190ff63cb43138fd5007a1d0407a82fd0bc615ac2a5822d050e0a3419b8e9700a2060436f80170052006c045809307aa26e2009c3b100e1004601086271e5a0bf4081400d80320016002806300420b444964009870a0292001c24b00c604e400488b30022000c456801d004a00cc006805302660c0441e87af044a0c4404a807b0b56004a00ec063053a0b7c3e98d1314ca22f2001c063002222cc004811700062444477890b01de0e2438f808f02b9000e031800309e6007401988f5041203bc04e805c803b018c14e82b914ca007403f401180c600240088117077222cc0118003800600cc15c807e8007018c14e820905be01743e987d50f5a1efc3ff8d130f1e1dfc532872511ea16942d380ef08ba0624171823d025208841118977004e01943ed87e300061dcc3bd81590bce021a011c06300120044459891111de020427a871f05360b2c45a808514d5004603188b3001204e402c80111116220c012801d14c9004603180231b4a03a47c982ff116600240708011116a00bc034811501760494016402f80c6008c04f800905fe3e4c07080110016067445a8da501d222cc017804102562a2c05d8938805f00bc05385dd03690166031829d1159008e03188b3001204e4011887f1116220c0d1802480a7018c01980810466020a011c0e100a601640118c09028601047e7405986023e4c070801100160e5c0118041105607f2029c3011f2603840088ea906023e4c070801100a6008c7868a2480a746240294011810a01642488dc70122004410b405d870a019c0ca401d9a3e0b7a004c8b300ba0534004806d1ef62b942f1869b003a017c030830d00d6242447e80830412210a035c063053a2b9434d806b00c6004c371851b1f5901ae031829d15ca1a6c10484f70dc622fa030c0631216020448984f3084a23e414a86e3062a048c22d8fad01d2216426183ce80bf008457286b51ef615ac09983030e82254c03080451dad007602e806d003a242c46d87f71225007603690ff003a030c054405d80c60534004830300da2b940be81731ef61a6c02f829d21fe13dc36c817f012e030c054805d00d5017e0318f7b1216020447c88db084a0a54100806b015201dc02ec1b1001e0722004c14d00c622cc036830900120a74061807500ba017c188806f065622d4042806680bf018c45986a501de0c2448f801309e6017c104809d8626200c262808f810a22d203ac02100fe0b7c3e88d111b6a23dc0be82a900d70384668405d80c60084004829d061205f40b982a921fe00746534009804201b40048ae51ef63f54796809304ce178402e400980c622cc47786a501de0a6c036891311de0204485806b0c56002446380a1011e081c03a82bf108901b6456806d029a018c52a830902e601dc882817d03360a7419780a90faa28fc3c78c2f013a406406280af075d01b6031829d14aa441419787d10faa34443c7809d116a2a2c03680128153038465540a78266036202fc3bb00bd0276042809d00b1015e02b8fe2814b03845ef409d8212049a000c001013901160008044814300040de409b800203fa00cc0010031025e0008e40812b0004244409380023cfa01cc03907b50236000902e811700e434840898002188a041c00112050206000890c80ff0004478407b8002233a03bc001043101b66da88be80d7000448988db0c5a02dc5258c4a80bf05e402f4069822a034c0164063804222ea030c1330f9e) (ReplayFast.packedGroup 2 0xc004800700220ec40338393000a1d0c0ab803b006e294434a8038801b0044512400b80ce011a004c24b00060c6400383e30012002c006829f017a4424007801101bd003e0d5912a801b22cc003800f06fa316400583370005002e03188b3001616a40014009800600242d480631166002e1be800b001a)) (q (ReplayFast.packedGroup 1 0x4408a808500150006001800707c600040518de300120444008800d066e0742000c009000e00440028085022a00b400090c8800b00140088054800b) (ReplayFast.packedGroup 0 0x3840038011000a0744000800300220cdc60440058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24688 : (runProg 6 (evenMask 217) (s24688,get4 s24688 0) p24688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u8 := (R (R (R (R (R Z4768 u15 15) u20 20) u72 72) u79 79) u84 84)
  have u39 := (R (R (R (R (R Z5200 u15 15) u20 20) u79 79) u84 84) u103 103)
  have good : Claims4 f s24688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1211 8),Z5801,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u39 Z1989 39),(R (R Z6931 u64 64) u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2764⟩,⟨⟨(R u65 Z239 65),(R (R Z5060 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1406,Z6106,Z1406,Z1406⟩,⟨Z2209,(R (R Z7369 u64 64) u128 128),Z2209,Z2209⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z507 u76 76),(R (R Z5252 u15 15) u79 79),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1532 93),Z6440,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3037⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5376 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1831,Z6692,Z1831,Z1831⟩,(R u49 Z2586 49),Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1260 29),Z5956,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2044,Z7057,Z2044,Z2044⟩,Z2783⟩,⟨⟨(R Z294 u72 72),Z5150,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1443,Z6156,Z1443,Z1443⟩,⟨(R u108 Z2271 108),Z7637,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2958⟩,⟨⟨(R u12 Z579 12),(R (R Z5294 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1592 93),Z6488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u109 Z2420 109),Z3067⟩,⟨⟨Z1119,(R (R Z5402 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u108 Z1859 108),(R (R Z6747 u64 64) u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2626,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,Z6000,Z1336,Z1336⟩,⟨(R u45 Z2089 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2818⟩,⟨⟨(R u8 Z357 8),(R (R Z5208 u15 15) u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1483 29),Z6210,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),Z7701,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2987⟩,⟨⟨Z696,(R (R Z5317 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1733 u33 33),Z6556,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2507 113),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1147,Z5547,Z1147,Z1147⟩,⟨Z1936,(R (R Z6828 u64 64) u128 128),Z1936,Z1936⟩,Z2665,Z3566⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1360,Z6056,Z1360,Z1360⟩,⟨(R u108 Z2164 108),(R (R Z7291 u64 64) u128 128),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2853⟩,⟨⟨(R u65 Z440 65),(R (R Z5228 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3005⟩,⟨⟨Z929,(R (R Z5350 u20 20) u84 84),Z929,Z929⟩,⟨Z1800,Z6612,Z1800,Z1800⟩,(R u49 Z2532 49),(R Z3232 u64 64)⟩,⟨⟨Z1183,Z5702,Z1183,Z1183⟩,⟨Z1963,Z6860,Z1963,Z1963⟩,Z2731,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1221 8),Z5852,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 Z1999 39),(R (R Z6981 u64 64) u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2771⟩,⟨⟨(R u8 Z260 8),(R (R Z5070 u15 15) u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1410,Z6120,Z1410,Z1410⟩,⟨(R u108 Z2218 108),(R (R Z7394 u64 64) u128 128),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z2891 u128 128)⟩,⟨⟨Z512,(R (R Z5257 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1536 93),Z6454,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R (R Z7848 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3044⟩,⟨⟨(R u29 Z1050 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,(R (R Z6708 u64 64) u128 128),Z1845,Z1845⟩,(R u49 Z2590 49),Z3399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5964,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R (R Z7106 u64 64) u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2787⟩,⟨⟨Z298,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),Z298,Z298⟩,⟨(R Z1462 u76 76),(R (R Z6166 u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u108 Z2279 108),(R (R Z7659 u64 64) u128 128),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z2967⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5299 u15 15) u79 79),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R Z1628 u64 64),Z6496,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R Z2457 u16 16) u44 44),(R u108 Z3081 108)⟩,⟨⟨Z1128,(R (R Z5408 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u108 Z1864 108),Z6758,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2640,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1345,Z6014,Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2831⟩,⟨⟨(R u8 Z365 8),(R (R Z5212 u15 15) u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1487 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2310 45),Z7707,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2991⟩,⟨⟨Z722,(R (R Z5328 u20 20) u84 84),Z722,Z722⟩,⟨(R Z1737 u33 33),Z6570,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2515 113),Z3158⟩,⟨⟨Z1158,Z5601,Z1158,Z1158⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,(R Z2676 u84 84),Z3589⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3876,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1380,Z6068,Z1380,Z1380⟩,⟨(R u108 Z2176 108),(R (R Z7342 u64 64) u128 128),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2865 u64 64)⟩,⟨⟨Z459,(R (R Z5233 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 Z1504 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z7742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3012⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5357 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6624,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2552 113),(R Z3259 u128 128)⟩,⟨⟨Z1193,Z5736,Z1193,Z1193⟩,⟨Z1971,(R (R Z6873 u64 64) u128 128),Z1971,Z1971⟩,Z2742,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3738,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1236,Z5870,Z1236,Z1236⟩,⟨(R u39 Z2032 39),Z6986,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2775⟩,⟨⟨Z267,(R (R Z5077 u20 20) u84 84),Z267,Z267⟩,⟨(R u12 Z1416 12),Z6134,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2224 108),(R (R Z7538 u64 64) u128 128),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5266 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z6462,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u45 Z2383 45),Z3048⟩,⟨⟨(R u93 Z1082 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z6720,Z1850,Z1850⟩,(R u113 Z2604 113),Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z5984,Z1307,Z1307⟩,⟨Z2068,Z7118,Z2068,Z2068⟩,(R u39 Z2801 39)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1468 29),Z6184,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7688,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z2976⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5308 u15 15) u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6524,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R u108 Z3092 108)⟩,⟨⟨Z1137,(R (R Z5413 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6769,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R Z2650 u20 20),Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,(R (R Z6026 u64 64) u128 128),Z1350,Z1350⟩,⟨Z2136,Z7180,Z2136,Z2136⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5219 u15 15) u79 79),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1491 93),Z6262,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2995⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5333 u20 20) u84 84),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1759 u97 97),Z6586,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2524 49),Z3201⟩,⟨⟨Z1173,Z5614,Z1173,Z1173⟩,⟨Z1950,Z6840,Z1950,Z1950⟩,(R Z2680 u84 84),Z3614⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3880,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1391,Z6084,Z1391,Z1391⟩,⟨Z2182,Z7348,Z2182,Z2182⟩,Z2870⟩,⟨⟨Z478,(R (R Z5243 u15 15) u79 79),Z478,Z478⟩,⟨(R u29 Z1508 29),Z6412,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R (R Z7758 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3026⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5363 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1818,Z6660,Z1818,Z1818⟩,(R u113 Z2556 113),Z3317⟩,⟨⟨Z1197,Z5751,Z1197,Z1197⟩,⟨Z1975,Z6889,Z1975,Z1975⟩,Z2749,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1251 u72 72),Z5907,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2038 39),(R (R Z7015 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2779⟩,⟨⟨Z290,(R (R Z5084 u20 20) u84 84),Z290,Z290⟩,⟨Z1426,Z6146,Z1426,Z1426⟩,⟨Z2235,(R (R Z7604 u64 64) u128 128),Z2235,Z2235⟩,Z2942⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5279 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z6476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2394 45),Z3052⟩,⟨⟨Z1107,(R (R Z5389 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1854,Z6732,Z1854,Z1854⟩,(R u113 Z2614 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z5994,Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z7124,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u39 Z2807 39)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1473 29),Z6196,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7694,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z2983⟩,⟨⟨Z671,(R (R Z5312 u15 15) u79 79),Z671,Z671⟩,⟨(R Z1654 u128 128),Z6538,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u49 Z2490 49),(R Z3100 u128 128)⟩,⟨⟨Z1143,Z5464,Z1143,Z1143⟩,⟨Z1924,Z6810,Z1924,Z1924⟩,(R Z2654 u20 20),Z3543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,⟨(R Z2158 u44 44),(R (R Z7247 u64 64) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2843⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5223 u15 15) u79 79),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1495 93),Z6280,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R (R Z7722 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2999⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5342 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),(R (R Z6598 u64 64) u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2528 49),(R Z3208 u128 128)⟩,⟨⟨Z1179,Z5669,Z1179,Z1179⟩,⟨Z1956,Z6848,Z1956,Z1956⟩,(R u113 Z2714 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,(R (R Z6098 u64 64) u128 128),Z1400,Z1400⟩,⟨Z2204,(R (R Z7352 u64 64) u128 128),Z2204,Z2204⟩,Z2878⟩,⟨⟨Z502,(R (R Z5247 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1528 93),Z6420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R (R Z7786 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3031⟩,⟨⟨Z980,(R (R Z5369 u20 20) u84 84),Z980,Z980⟩,⟨Z1824,Z6676,Z1824,Z1824⟩,(R u49 Z2576 49),Z3325⟩,⟨⟨Z1201,Z5785,Z1201,Z1201⟩,⟨(R u39 Z1983 39),Z6901,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2757,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3715,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u8 Z1215 8),Z5847,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1994 39),Z6948,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2768⟩,⟨⟨Z244,(R (R Z5062 u15 15) u79 79),Z244,Z244⟩,⟨Z1407,Z6108,Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z7371,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z508 u76 76),(R (R Z5254 u15 15) u79 79),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1533 93),Z6444,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),(R (R Z7816 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3038⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5377 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,(R u49 Z2587 49),Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1261 29),Z5958,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2045 8),Z7065,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2784⟩,⟨⟨(R Z295 u72 72),Z5163,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1446,Z6160,Z1446,Z1446⟩,⟨(R u108 Z2273 108),Z7638,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2959⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5295 u15 15) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1594 93),(R (R Z6490 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2433 u79 79) u103 103),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z1122,(R (R Z5403 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1860,Z6753,Z1860,Z1860⟩,Z2628,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨(R Z2107 u33 33),(R (R Z7144 u64 64) u128 128),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2820⟩,⟨⟨(R u8 Z359 8),(R (R Z5209 u15 15) u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1484 93),Z6212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z7703,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2988⟩,⟨⟨(R u80 Z708 80),(R (R Z5320 u20 20) u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1734 u33 33),Z6560,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2508 113),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1148,Z5550,Z1148,Z1148⟩,⟨Z1937,Z6829,Z1937,Z1937⟩,Z2666,Z3570⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1368,Z6060,Z1368,Z1368⟩,⟨(R u108 Z2165 108),(R (R Z7319 u64 64) u128 128),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2856⟩,⟨⟨(R u65 Z446 65),(R (R Z5229 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),Z6354,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z7733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3006⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5352 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1801,Z6614,Z1801,Z1801⟩,(R u113 Z2549 113),(R Z3234 u64 64)⟩,⟨⟨Z1184,Z5704,Z1184,Z1184⟩,⟨Z1966,Z6861,Z1966,Z1966⟩,Z2734,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1223 u20 20),Z5857,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z2001 39),Z6982,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2772⟩,⟨⟨(R u8 Z261 8),(R (R Z5071 u15 15) u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1411,Z6122,Z1411,Z1411⟩,⟨(R u108 Z2219 108),Z7501,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u12 Z522 12),(R (R Z5259 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1553,Z6456,Z1553,Z1553⟩,(R u109 Z2363 109),Z3045⟩,⟨⟨(R u93 Z1070 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),(R (R Z6712 u64 64) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u49 Z2591 49),Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z5968,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),Z7107,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u39 Z2795 39)⟩,⟨⟨(R Z299 u72 72),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z6168 u64 64) u128 128),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u108 Z2280 108),(R (R Z7666 u64 64) u128 128),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2970⟩,⟨⟨Z618,(R (R Z5300 u15 15) u79 79),Z618,Z618⟩,⟨(R (R Z1629 u16 16) u64 64),Z6500,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R u108 Z3086 108)⟩,⟨⟨Z1133,(R (R Z5409 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1867,(R (R Z6763 u64 64) u128 128),Z1867,Z1867⟩,Z2642,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,Z6016,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u8 Z366 8),(R (R Z5213 u15 15) u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z7708,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2992⟩,⟨⟨(R u80 Z819 80),(R (R Z5329 u20 20) u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z3179 u64 64)⟩,⟨⟨Z1167,Z5605,Z1167,Z1167⟩,⟨Z1946,Z6836,Z1946,Z1946⟩,(R Z2677 u84 84),Z3591⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,Z6070,Z1383,Z1383⟩,⟨(R u108 Z2177 108),Z7343,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u12 Z471 12),(R (R Z5234 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1505 29),Z6402,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z7746,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3015⟩,⟨⟨(R Z934 u81 81),(R (R Z5358 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6626 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2553 113),(R Z3260 u128 128)⟩,⟨⟨Z1194,Z5740,Z1194,Z1194⟩,⟨Z1972,(R (R Z6880 u64 64) u128 128),Z1972,Z1972⟩,Z2743,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1242,Z5883,Z1242,Z1242⟩,⟨(R u39 Z2033 39),Z6987,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2776⟩,⟨⟨Z281,(R (R Z5078 u20 20) u84 84),Z281,Z281⟩,⟨(R u12 Z1419 12),Z6136,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2225 108),(R (R Z7545 u64 64) u128 128),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5267 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z6464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3049⟩,⟨⟨(R u93 Z1083 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z6723,Z1851,Z1851⟩,(R u113 Z2605 113),Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,Z5988,Z1321,Z1321⟩,⟨Z2070,Z7119,Z2070,Z2070⟩,(R u39 Z2803 39)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1469 29),Z6186,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7689,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5309 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1640 80),(R (R Z6532 u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u108 (R u80 Z2468 80) 108),Z3093⟩,⟨⟨Z1139,(R (R Z5414 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6771,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2651 u20 20),Z3538⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,(R (R Z6028 u64 64) u128 128),Z1353,Z1353⟩,⟨Z2144,(R (R Z7187 u64 64) u128 128),Z2144,Z2144⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5220 u15 15) u79 79),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1492 93),Z6264,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z7718,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2996⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z5339 u20 20) u84 84),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1760 u97 97),Z6588,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2525 49),(R Z3205 u128 128)⟩,⟨⟨Z1175,Z5657,Z1175,Z1175⟩,⟨Z1951,Z6842,Z1951,Z1951⟩,(R u49 Z2682 49),Z3615⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3881,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z6088,Z1393,Z1393⟩,⟨Z2187,Z7349,Z2187,Z2187⟩,Z2872⟩,⟨⟨Z491,(R (R Z5244 u15 15) u79 79),Z491,Z491⟩,⟨(R u29 Z1509 29),Z6414,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R (R Z7767 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3028⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5364 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1819,Z6664,Z1819,Z1819⟩,(R u113 Z2557 113),Z3318⟩,⟨⟨Z1198,Z5757,Z1198,Z1198⟩,⟨Z1976,Z6890,Z1976,Z1976⟩,Z2750,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5942,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z7036 u64 64) u128 128),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z2780⟩,⟨⟨Z291,Z5092,Z291,Z291⟩,⟨(R u12 Z1429 12),Z6148,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2241,(R (R Z7611 u64 64) u128 128),Z2241,Z2241⟩,Z2946⟩,⟨⟨(R u12 Z567 12),(R (R Z5281 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),Z6478,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3054⟩,⟨⟨Z1108,(R (R Z5398 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u108 Z1855 108),Z6736,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u113 Z2615 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨(R (R Z2080 u72 72) u103 103),Z7125,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2809⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R (R Z5205 u15 15) u20 20) u79 79) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1474 29),Z6198,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R (R Z7696 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2984⟩,⟨⟨(R Z693 u16 16),(R (R Z5313 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1712,Z6548,Z1712,Z1712⟩,(R u49 Z2499 49),Z3105⟩,⟨⟨Z1144,Z5526,Z1144,Z1144⟩,⟨Z1925,(R (R Z6817 u64 64) u128 128),Z1925,Z1925⟩,Z2659,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1357,Z6040,Z1357,Z1357⟩,⟨(R Z2159 u44 44),(R (R Z7256 u64 64) u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2846⟩,⟨⟨(R u1 Z408 1),(R (R Z5224 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),Z6284,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z7723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3000⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5343 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1765,(R (R Z6600 u64 64) u128 128),Z1765,Z1765⟩,(R u49 Z2529 49),Z3209⟩,⟨⟨Z1180,Z5670,Z1180,Z1180⟩,⟨Z1957,Z6850,Z1957,Z1957⟩,(R u113 Z2719 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,(R (R Z6100 u64 64) u128 128),Z1401,Z1401⟩,⟨Z2205,Z7354,Z2205,Z2205⟩,Z2879⟩,⟨⟨Z503,(R (R Z5248 u15 15) u79 79),Z503,Z503⟩,⟨(R u93 Z1529 93),Z6428,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z7806,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3032⟩,⟨⟨Z982,(R (R Z5370 u20 20) u84 84),Z982,Z982⟩,⟨Z1825,Z6680,Z1825,Z1825⟩,(R u49 Z2577 49),Z3328⟩,⟨⟨(R u8 Z1204 8),Z5788,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z1984 39),Z6906,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2759,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1216,Z5848,Z1216,Z1216⟩,⟨(R u39 Z1996 39),Z6971,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2769⟩,⟨⟨Z247,(R (R Z5064 u15 15) u79 79),Z247,Z247⟩,⟨Z1408,Z6114,Z1408,Z1408⟩,⟨(R Z2212 u44 44),(R (R Z7376 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2889⟩,⟨⟨(R Z509 u76 76),(R (R Z5255 u15 15) u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3042⟩,⟨⟨(R Z988 u81 81),(R (R Z5378 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1837,(R (R Z6700 u64 64) u128 128),Z1837,Z1837⟩,(R u49 Z2588 49),Z3393⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2046 8),(R (R Z7067 u64 64) u128 128),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2785⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1452,Z6164,Z1452,Z1452⟩,⟨(R u108 Z2274 108),Z7641,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2962⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5296 u15 15) u79 79),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1606,(R (R Z6492 u64 64) u128 128),Z1606,Z1606⟩,Z2435,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z1125,(R (R Z5405 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u108 Z1861 108),Z6754,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2633,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,Z6008,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z7148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2822⟩,⟨⟨(R u8 Z360 8),(R (R Z5210 u15 15) u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1485 93),Z6216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R (R Z7704 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2989⟩,⟨⟨(R u80 Z711 80),(R (R Z5323 u20 20) u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1735 u33 33),Z6564,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2511 113),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1154,Z5587,Z1154,Z1154⟩,⟨Z1940,Z6830,Z1940,Z1940⟩,Z2671,Z3572⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3874,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1369,Z6062,Z1369,Z1369⟩,⟨Z2171,(R (R Z7331 u64 64) u128 128),Z2171,Z2171⟩,Z2859⟩,⟨⟨(R u65 Z447 65),(R (R Z5231 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z6362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z7735,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3009⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5353 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1811,Z6616,Z1811,Z1811⟩,(R u113 Z2550 113),(R Z3235 u64 64)⟩,⟨⟨Z1186,Z5718,Z1186,Z1186⟩,⟨Z1967,(R (R Z6862 u64 64) u128 128),Z1967,Z1967⟩,Z2736,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,Z5859,Z1229,Z1229⟩,⟨(R u39 Z2002 39),Z6983,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2773⟩,⟨⟨(R u8 Z262 8),(R (R Z5072 u15 15) u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1412,Z6130,Z1412,Z1412⟩,⟨(R u108 Z2220 108),Z7517,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z554,(R (R Z5264 u15 15) u79 79),Z554,Z554⟩,⟨(R u29 Z1554 29),Z6458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2364 109),Z3046⟩,⟨⟨(R u93 Z1076 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6713,Z1847,Z1847⟩,(R u113 Z2602 113),Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5980,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),Z7110,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2796⟩,⟨⟨Z300,(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),Z300,Z300⟩,⟨(R (R Z1464 u76 76) u84 84),Z6172,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u108 Z2282 108),(R (R Z7684 u64 64) u128 128),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2973⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5302 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6516,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R Z2459 u16 16) u64 64),Z3087⟩,⟨⟨Z1134,(R (R Z5411 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,Z2645,Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z6020,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u8 Z369 8),(R (R Z5215 u15 15) u79 79),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1489 93),Z6248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z7709,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2993⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z5330 u20 20) u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1750,Z6578,Z1750,Z1750⟩,Z2522,(R Z3181 u64 64)⟩,⟨⟨Z1171,Z5606,Z1171,Z1171⟩,⟨Z1947,(R (R Z6838 u64 64) u128 128),Z1947,Z1947⟩,(R Z2678 u84 84),Z3594⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3878,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,Z6072,Z1388,Z1388⟩,⟨(R u108 Z2178 108),Z7344,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2867⟩,⟨⟨(R u12 Z472 12),(R (R Z5235 u15 15) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1506 29),Z6404,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R (R Z7747 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3018⟩,⟨⟨Z936,(R (R Z5359 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1815 u97 97),(R (R Z6628 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2554 113),(R Z3261 u128 128)⟩,⟨⟨Z1195,Z5742,Z1195,Z1195⟩,⟨Z1973,(R (R Z6882 u64 64) u128 128),Z1973,Z1973⟩,Z2747,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5886,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6990,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2777⟩,⟨⟨Z282,(R (R Z5079 u20 20) u84 84),Z282,Z282⟩,⟨(R u12 Z1423 12),Z6138,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2230,(R (R Z7577 u64 64) u128 128),Z2230,Z2230⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5274 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z6470,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 Z2385 45),Z3050⟩,⟨⟨(R Z1091 u81 81),(R (R Z5387 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u108 Z1852 108),Z6726,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u113 Z2612 113),Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨Z2073,Z7120,Z2073,Z2073⟩,(R u39 Z2804 39)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z6188,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7691,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z2979⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5310 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1646 80),Z6534,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u108 (R u80 Z2474 80) 108),(R u108 Z3094 108)⟩,⟨⟨Z1140,(R (R Z5416 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6773,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2652 u20 20),Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,Z6030,Z1354,Z1354⟩,⟨Z2156,(R (R Z7237 u64 64) u128 128),Z2156,Z2156⟩,Z2840⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5221 u15 15) u79 79),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z7719,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2997⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5340 u20 20) u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1761 u97 97),Z6592,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2526 49),(R Z3206 u128 128)⟩,⟨⟨Z1177,Z5660,Z1177,Z1177⟩,⟨Z1953,Z6846,Z1953,Z1953⟩,(R u113 Z2708 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z6092,Z1394,Z1394⟩,⟨Z2189,Z7350,Z2189,Z2189⟩,Z2873⟩,⟨⟨Z492,(R (R Z5245 u15 15) u79 79),Z492,Z492⟩,⟨(R u29 Z1510 29),Z6416,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z7770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3029⟩,⟨⟨(R Z962 u17 17),(R (R Z5366 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1821,Z6668,Z1821,Z1821⟩,(R u113 Z2558 113),Z3319⟩,⟨⟨Z1199,Z5775,Z1199,Z1199⟩,⟨(R u39 Z1978 39),Z6893,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2754,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5950 u64 64) u128 128),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z7042,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,Z2781⟩,⟨⟨Z292,Z5117,Z292,Z292⟩,⟨(R u12 Z1432 12),Z6152,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 Z2269 108),(R (R Z7632 u64 64) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2947⟩,⟨⟨(R u12 Z568 12),(R (R Z5283 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1583 93),Z6480,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u109 Z2409 109),Z3056⟩,⟨⟨Z1111,(R (R Z5399 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1856,Z6737,Z1856,Z1856⟩,(R u113 Z2616 113),Z3491⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1333,Z5997,Z1333,Z1333⟩,⟨(R (R Z2081 u72 72) u103 103),Z7126,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2815⟩,⟨⟨(R u8 Z354 8),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1475 29),Z6200,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z7697,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2985⟩,⟨⟨(R Z694 u16 16),(R (R Z5315 u20 20) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,Z6552,Z1723,Z1723⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1145,Z5531,Z1145,Z1145⟩,⟨Z1930,Z6818,Z1930,Z1930⟩,Z2660,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,Z6052,Z1358,Z1358⟩,⟨(R Z2160 u44 44),(R (R Z7271 u64 64) u128 128),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2847⟩,⟨⟨(R u1 Z421 1),(R (R Z5225 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1497 93),Z6288,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z7724,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3002⟩,⟨⟨Z926,(R (R Z5345 u20 20) u84 84),Z926,Z926⟩,⟨(R u39 Z1770 39),Z6606,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2530 49),Z3211⟩,⟨⟨Z1181,Z5671,Z1181,Z1181⟩,⟨Z1960,(R (R Z6855 u64 64) u128 128),Z1960,Z1960⟩,(R u113 Z2720 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,Z6102,Z1402,Z1402⟩,⟨Z2206,Z7356,Z2206,Z2206⟩,Z2882⟩,⟨⟨Z504,(R (R Z5249 u15 15) u79 79),Z504,Z504⟩,⟨(R u93 Z1530 93),Z6432,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3034⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5373 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1828,(R (R Z6686 u64 64) u128 128),Z1828,Z1828⟩,(R u49 Z2578 49),Z3331⟩,⟨⟨Z1205,Z5799,Z1205,Z1205⟩,⟨(R u39 Z1986 39),(R (R Z6916 u64 64) u128 128),(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2762,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1217 8),Z5851,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z1998 39),Z6974,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2770⟩,⟨⟨(R u8 Z250 8),(R (R Z5069 u15 15) u79 79),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1409,Z6118,Z1409,Z1409⟩,⟨(R u108 Z2217 108),(R (R Z7387 u64 64) u128 128),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z511 u76 76),(R (R Z5256 u15 15) u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1535 93),Z6452,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3043⟩,⟨⟨(R u29 Z1044 29),(R (R Z5379 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1844 u44 44),Z6704,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u49 Z2589 49),Z3395⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z5962,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R (R Z7094 u64 64) u128 128),Z2047,Z2047⟩,Z2786⟩,⟨⟨(R Z297 u72 72),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z6165 u64 64) u128 128),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2276 108),(R (R Z7642 u64 64) u128 128),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2965⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5297 u15 15) u79 79),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R Z1627 u16 16),Z6494,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R (R Z2456 u44 44) u64 64),Z3080⟩,⟨⟨Z1127,(R (R Z5407 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u108 Z1862 108),Z6756,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2639,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1344,Z6012,Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2828⟩,⟨⟨(R u8 Z363 8),(R (R Z5211 u15 15) u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1486 93),Z6228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z7706,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2990⟩,⟨⟨(R u80 Z712 80),(R (R Z5326 u20 20) u84 84),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1736 u33 33),(R (R Z6568 u64 64) u128 128),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2512 113),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1155,Z5595,Z1155,Z1155⟩,⟨Z1941,Z6831,Z1941,Z1941⟩,Z2675,Z3575⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3875,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1370,Z6064,Z1370,Z1370⟩,⟨(R u108 Z2174 108),Z7332,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z2864 u64 64)⟩,⟨⟨Z455,(R (R Z5232 u15 15) u79 79),Z455,Z455⟩,⟨(R u29 Z1503 29),Z6366,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R (R Z7740 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3011⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5354 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6620,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2551 113),(R Z3258 u128 128)⟩,⟨⟨Z1187,Z5735,Z1187,Z1187⟩,⟨Z1969,Z6872,Z1969,Z1969⟩,Z2738,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1231,Z5869,Z1231,Z1231⟩,⟨Z2030,Z6984,Z2030,Z2030⟩,Z2774⟩,⟨⟨(R u8 Z263 8),(R (R Z5075 u20 20) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1413,Z6132,Z1413,Z1413⟩,⟨(R u108 Z2223 108),Z7519,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u113 Z2921 113)⟩,⟨⟨Z558,(R (R Z5265 u15 15) u79 79),Z558,Z558⟩,⟨(R u29 Z1555 29),Z6460,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2365 109),Z3047⟩,⟨⟨(R u93 Z1077 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1849 108),Z6719,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u113 Z2603 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1304 u81 81),Z5982,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2067,(R (R Z7117 u64 64) u128 128),Z2067,Z2067⟩,(R u39 Z2797 39)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6182,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u108 Z2285 108),(R (R Z7687 u64 64) u128 128),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z2975⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5307 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6520,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R u108 Z3088 108)⟩,⟨⟨Z1135,(R (R Z5412 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6768,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2649,Z3531⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,Z6024,Z1349,Z1349⟩,⟨(R Z2133 u97 97),Z7178,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u8 Z372 8),(R (R Z5218 u15 15) u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1490 93),Z6254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z7710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2994⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z5331 u20 20) u84 84),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,(R u49 Z2523 49),(R Z3182 u64 64)⟩,⟨⟨Z1172,Z5610,Z1172,Z1172⟩,⟨Z1948,Z6839,Z1948,Z1948⟩,(R Z2679 u84 84),Z3613⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3879,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1390,Z6080,Z1390,Z1390⟩,⟨Z2180,Z7345,Z2180,Z2180⟩,Z2869⟩,⟨⟨(R u12 Z475 12),(R (R Z5236 u15 15) u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1507 29),Z6408,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z7757,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3023⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5360 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6656,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2555 113),Z3263⟩,⟨⟨Z1196,Z5750,Z1196,Z1196⟩,⟨Z1974,(R (R Z6883 u64 64) u128 128),Z1974,Z1974⟩,Z2748,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5902,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6991 u64 64) u128 128),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2778⟩,⟨⟨Z283,(R (R Z5081 u20 20) u84 84),Z283,Z283⟩,⟨(R u12 Z1425 12),Z6140,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2233,Z7585,Z2233,Z2233⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z562 u76 76),(R (R Z5276 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),Z6472,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3051⟩,⟨⟨Z1095,(R (R Z5388 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R (R Z6730 u64 64) u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u113 Z2613 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1324,Z5992,Z1324,Z1324⟩,⟨(R (R Z2078 u72 72) u103 103),Z7122,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u39 Z2806 39)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1471 29),Z6194,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z7692,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z2982⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5311 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1649 80),Z6536,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u108 (R u80 Z2479 80) 108),(R u108 Z3098 108)⟩,⟨⟨Z1142,(R (R Z5417 u20 20) u84 84),Z1142,Z1142⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6778 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2653 u20 20),Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z6032,Z1355,Z1355⟩,⟨(R Z2157 u44 44),Z7240,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2841⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5222 u15 15) u79 79),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1494 93),Z6276,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z7720,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2998⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5341 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),Z6596,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2527 49),(R Z3207 u128 128)⟩,⟨⟨Z1178,Z5662,Z1178,Z1178⟩,⟨Z1954,(R (R Z6847 u64 64) u128 128),Z1954,Z1954⟩,(R u113 Z2713 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z6096,Z1395,Z1395⟩,⟨Z2203,Z7351,Z2203,Z2203⟩,Z2876⟩,⟨⟨Z495,(R (R Z5246 u15 15) u79 79),Z495,Z495⟩,⟨(R u93 Z1527 93),Z6418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),(R (R Z7775 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3030⟩,⟨⟨Z979,(R (R Z5368 u20 20) u84 84),Z979,Z979⟩,⟨Z1822,(R (R Z6672 u64 64) u128 128),Z1822,Z1822⟩,Z2575,Z3320⟩,⟨⟨Z1200,Z5783,Z1200,Z1200⟩,⟨(R u39 Z1982 39),(R (R Z6900 u64 64) u128 128),(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2755,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),Z5954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2043 8),Z7056,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2782⟩,⟨⟨Z293,Z5148,Z293,Z293⟩,⟨Z1440,Z6154,Z1440,Z1440⟩,⟨(R u108 Z2270 108),Z7635,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2952⟩,⟨⟨(R u12 Z573 12),(R (R Z5284 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1590 93),Z6484,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u109 Z2411 109),Z3061⟩,⟨⟨Z1114,(R (R Z5401 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z6740,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2617 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1335,Z5998,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2817⟩,⟨⟨(R u8 Z356 8),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1477 29),Z6202,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z7699,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2986⟩,⟨⟨(R Z695 u16 16),(R (R Z5316 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1730,Z6554,Z1730,Z1730⟩,(R u113 Z2506 113),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1146,Z5542,Z1146,Z1146⟩,⟨Z1935,Z6821,Z1935,Z1935⟩,Z2662,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1359,Z6054,Z1359,Z1359⟩,⟨(R Z2162 u44 44),(R (R Z7282 u64 64) u128 128),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2852⟩,⟨⟨(R u65 Z434 65),(R (R Z5226 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),(R (R Z6290 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3003⟩,⟨⟨Z927,(R (R Z5349 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1789 u33 33),Z6608,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2531 49),Z3228⟩,⟨⟨Z1182,Z5694,Z1182,Z1182⟩,⟨Z1962,Z6857,Z1962,Z1962⟩,(R u113 Z2726 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5058 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,Z6105,Z1403,Z1403⟩,⟨Z2208,(R (R Z7361 u64 64) u128 128),Z2208,Z2208⟩,Z2885⟩,⟨⟨(R Z506 u76 76),(R (R Z5251 u15 15) u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1531 93),Z6436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3035⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5375 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1830,(R (R Z6688 u64 64) u128 128),Z1830,Z1830⟩,(R u49 Z2579 49),Z3333⟩,⟨⟨(R u8 Z1209 8),Z5800,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u39 Z1987 39),Z6927,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2763,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24688 ok24688)
